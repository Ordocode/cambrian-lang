// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `std::math::abs` vectors with exact expected values, shared by the EVM and
//! Lean gates: `tests/fixtures/std_abs_wide.{cam,tsv}`.

#![allow(dead_code)]

pub const CAM: &str = include_str!("../fixtures/std_abs_wide.cam");
const TSV: &str = include_str!("../fixtures/std_abs_wide.tsv");

pub struct Vector {
    pub bits: usize,
    /// Two's complement hex digits without a prefix.
    pub x: &'static str,
    /// `|x|`, hex digits without a prefix.
    pub abs: &'static str,
}

impl Vector {
    /// `x` is the smallest value, the only one whose `|x|` has the same bits.
    pub fn smallest(&self) -> bool {
        self.x == self.abs && self.is_negative()
    }

    pub fn is_negative(&self) -> bool {
        self.x.len() == self.bits / 4 && self.x.as_bytes()[0] >= b'8'
    }

    /// Every route of the fixture that takes this operand, with the member a
    /// `store` route writes.
    pub fn routes(&self) -> Vec<(String, Option<&'static str>)> {
        let mut out = vec![(format!("abs{}", self.bits), None)];
        match self.bits {
            8 => out.push(("storeAbs8".into(), Some("m_byte"))),
            256 => out.extend([("pureAbs256".into(), None), ("storeAbs256".into(), Some("m_word"))]),
            _ => {}
        }
        out
    }
}

pub fn vectors() -> Vec<Vector> {
    let rows: Vec<Vector> = TSV
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&'static str> = l.split('\t').collect();
            let [bits, x, abs] = f[..] else { panic!("bad vector: {l}") };
            Vector { bits: bits.parse().expect("bits"), x, abs }
        })
        .collect();
    for bits in [8, 64, 128, 256] {
        let at = || rows.iter().filter(move |v| v.bits == bits);
        assert_eq!(at().filter(|v| v.smallest()).count(), 1, "the smallest value at {bits} bits");
        assert!(at().any(|v| v.is_negative() && !v.smallest()), "negative vectors at {bits} bits");
    }
    rows
}
