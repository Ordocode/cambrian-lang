// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `std::math::{divc, divr, pow}` vectors with exact expected values, shared by
//! the EVM and Lean gates: `tests/fixtures/std_div_pow_wide.{cam,tsv}`.

#![allow(dead_code)]

pub const CAM: &str = include_str!("../fixtures/std_div_pow_wide.cam");
const TSV: &str = include_str!("../fixtures/std_div_pow_wide.tsv");

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Exact {
    /// Hex digits without a prefix; may be wider than the operands.
    Value(&'static str),
    /// A power outside every width, not written out.
    Huge,
    ZeroDivisor,
}

pub struct Vector {
    /// `divc`, `divr` or `pow`.
    pub function: &'static str,
    pub bits: usize,
    pub x: &'static str,
    /// The divisor, or the `u64` exponent of `pow`.
    pub y: &'static str,
    pub exact: Exact,
}

impl Vector {
    /// The exact value, when it is a `bits`-wide one.
    pub fn fitting(&self) -> Option<&'static str> {
        match self.exact {
            Exact::Value(v) if v.len() <= self.bits / 4 => Some(v),
            _ => None,
        }
    }

    /// The exact value modulo `2 ^ bits`, when it is written out.
    pub fn wrapped(&self) -> Option<&'static str> {
        match self.exact {
            Exact::Value(v) => Some(&v[v.len().saturating_sub(self.bits / 4)..]),
            _ => None,
        }
    }

    /// The panic code on EVM and under `overflow-panic`.
    pub fn panic(&self) -> Option<&'static str> {
        match self.exact {
            Exact::ZeroDivisor => Some("0x12"),
            _ if self.fitting().is_none() => Some("0x11"),
            _ => None,
        }
    }

    /// An exponent Lean's total `pow` / `powNat`, which multiply once per unit,
    /// can evaluate.
    pub fn small_exponent(&self) -> bool {
        self.function != "pow" || self.y.len() <= 3
    }

    /// The width of `y`.
    pub fn y_bits(&self) -> usize {
        if self.function == "pow" { 64 } else { self.bits }
    }

    /// Every route of the fixture that takes these operands, with the member a
    /// `store` route writes.
    pub fn routes(&self) -> Vec<(String, Option<&'static str>)> {
        let (f, bits) = (self.function, self.bits);
        let name = |prefix: &str| format!("{prefix}{}{}{bits}", f[..1].to_uppercase(), &f[1..]);
        let mut out = vec![(format!("{f}{bits}"), None)];
        if bits == 256 {
            out.extend([(name("pure"), None), (name("usize"), None), (name("store"), Some("m_word"))]);
        } else if f == "pow" && bits == 8 {
            out.push((name("store"), Some("m_byte")));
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
            let [function, bits, x, y, r] = f[..] else { panic!("bad vector: {l}") };
            let exact = match r {
                "-" => Exact::ZeroDivisor,
                "!" => Exact::Huge,
                v => Exact::Value(v),
            };
            Vector { function, bits: bits.parse().expect("bits"), x, y, exact }
        })
        .collect();
    // Every kind of row at every width.
    for bits in [8, 64, 128, 256] {
        for (function, code) in [("divc", "0x12"), ("divr", "0x12"), ("pow", "0x11")] {
            let at = || rows.iter().filter(move |v| v.bits == bits && v.function == function);
            assert!(at().any(|v| v.panic().is_none()), "{function} vectors at {bits} bits");
            assert!(at().any(|v| v.panic() == Some(code)), "failing {function} vectors at {bits} bits");
        }
    }
    rows
}
