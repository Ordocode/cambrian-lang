// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `std::math::{muldiv, muldivmod}` vectors with exact expected values, shared
//! by the EVM and Lean gates: `tests/fixtures/std_muldiv_wide.{cam,tsv}`.

#![allow(dead_code)]

pub const CAM: &str = include_str!("../fixtures/std_muldiv_wide.cam");
const TSV: &str = include_str!("../fixtures/std_muldiv_wide.tsv");

/// Hex digits without a prefix. The quotient and the remainder of the exact
/// product are `None` for a zero divisor.
pub struct Vector {
    pub bits: usize,
    pub x: &'static str,
    pub y: &'static str,
    pub z: &'static str,
    pub exact: Option<(&'static str, &'static str)>,
}

impl Vector {
    /// The exact quotient is a `bits`-wide value.
    pub fn fits(&self) -> bool {
        self.exact.is_some_and(|(q, _)| q.len() <= self.bits / 4)
    }

    /// The exact quotient modulo `2 ^ bits`.
    pub fn wrapped(&self) -> Option<(&'static str, &'static str)> {
        self.exact.map(|(q, r)| (&q[q.len().saturating_sub(self.bits / 4)..], r))
    }
}

pub fn vectors() -> Vec<Vector> {
    let rows: Vec<Vector> = TSV
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&'static str> = l.split('\t').collect();
            let [bits, x, y, z, q, r] = f[..] else { panic!("bad vector: {l}") };
            Vector { bits: bits.parse().expect("bits"), x, y, z, exact: (z != "0").then_some((q, r)) }
        })
        .collect();
    // Every kind of row at every width.
    for bits in [8, 64, 128, 256] {
        let at = || rows.iter().filter(move |v| v.bits == bits);
        assert!(at().any(Vector::fits) && at().any(|v| v.exact.is_none()), "vectors at {bits} bits");
        assert!(at().any(|v| v.exact.is_some() && !v.fits()), "overflowing vectors at {bits} bits");
    }
    rows
}
