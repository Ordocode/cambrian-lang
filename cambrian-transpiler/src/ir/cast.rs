// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! The explicit `as` conversions the checker admits, classified by what they do
//! to the value. A cast annotation is not evidence the operand is convertible.

use super::ty::{Scalar, Ty};
use crate::target::Domain;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExplicitCast {
    Integer {
        source_bits: u16,
        source_signed: bool,
        target_bits: u16,
        target_signed: bool,
    },
    BooleanToInteger {
        target_bits: u16,
        target_signed: bool,
    },
    /// A fixed word is a bit pattern, not a checked integer.
    IntegerToFixedWord {
        source_bits: u16,
        word_bits: u16,
    },
    FixedWordToInteger {
        word_bits: u16,
        target_bits: u16,
    },
    /// EVM addresses are the low 160 bits of the integer.
    IntegerToAddress {
        source_bits: u16,
    },
    /// Checked below 160 bits, like an integer narrowing (SL-29).
    AddressToInteger {
        target_bits: u16,
    },
    EraseAddressEntity,
    /// `x as Address<I>` for an `extern entity I` whose routes the entity of `x`
    /// provides (C37). The value is the same address.
    RetypeAddress,
    Identity,
}

pub const EVM_ADDRESS_BITS: u16 = 160;

fn fixed_word_bits(ty: &Ty) -> Option<u16> {
    match ty {
        Ty::Scalar(Scalar::Pubkey) => Some(256),
        Ty::Scalar(Scalar::BytesN(n)) => Some(u16::from(*n) * 8),
        _ => None,
    }
}

fn is_address(ty: &Ty) -> bool {
    matches!(ty, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_))
}

impl ExplicitCast {
    /// Whether every source integer value is representable in the target.
    pub fn integer_is_lossless(self) -> Option<bool> {
        let Self::Integer {
            source_bits,
            source_signed,
            target_bits,
            target_signed,
        } = self
        else {
            return None;
        };
        Some(match (source_signed, target_signed) {
            (false, false) | (true, true) => target_bits >= source_bits,
            (false, true) => target_bits > source_bits,
            (true, false) => false,
        })
    }

    pub fn resolve(source: &Ty, target: &Ty, domain: Domain) -> Option<Self> {
        let target_int = target.integer(domain);
        if let (Some((source_bits, source_signed)), Some((target_bits, target_signed))) =
            (source.integer(domain), target_int)
        {
            return Some(Self::Integer {
                source_bits,
                source_signed,
                target_bits,
                target_signed,
            });
        }
        if *source == Ty::BOOL {
            if let Some((target_bits, target_signed)) = target_int {
                return Some(Self::BooleanToInteger {
                    target_bits,
                    target_signed,
                });
            }
        }
        if let (Some((source_bits, false)), Some(word_bits)) =
            (source.integer(domain), fixed_word_bits(target))
        {
            if source_bits == word_bits || (word_bits == 256 && source_bits < word_bits) {
                return Some(Self::IntegerToFixedWord {
                    source_bits,
                    word_bits,
                });
            }
        }
        if let (Some(word_bits), Some((target_bits, false))) = (fixed_word_bits(source), target_int)
        {
            if target_bits == word_bits {
                return Some(Self::FixedWordToInteger {
                    word_bits,
                    target_bits,
                });
            }
        }
        if matches!(source, Ty::TypedAddress(_)) && *target == Ty::Scalar(Scalar::Address) {
            return Some(Self::EraseAddressEntity);
        }
        if domain == Domain::Evm {
            if *target == Ty::Scalar(Scalar::Address) {
                if let Some((source_bits, false)) = source.integer(domain) {
                    return Some(Self::IntegerToAddress { source_bits });
                }
            }
            if is_address(source) {
                if let Some((target_bits, false)) = target_int {
                    return Some(Self::AddressToInteger { target_bits });
                }
            }
        }
        if source == target && matches!(source, Ty::Scalar(_) | Ty::TypedAddress(_)) {
            return Some(Self::Identity);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(bits: u16, signed: bool) -> Ty {
        if signed {
            Ty::int(bits)
        } else {
            Ty::uint(bits)
        }
    }

    #[test]
    fn integer_losslessness_covers_both_endpoints_of_the_source() {
        let fits = |v: i128, bits: u16, signed: bool| -> bool {
            if signed {
                let half = 1i128 << (bits.min(127) - 1);
                bits >= 128 || (-half..half).contains(&v)
            } else {
                v >= 0 && (bits >= 127 || v < (1i128 << bits))
            }
        };
        for sb in [8u16, 16, 32, 64] {
            for ss in [false, true] {
                for tb in [8u16, 16, 32, 64, 128] {
                    for ts in [false, true] {
                        let (lo, hi) = if ss {
                            (-(1i128 << (sb - 1)), (1i128 << (sb - 1)) - 1)
                        } else {
                            (0, (1i128 << sb) - 1)
                        };
                        let expected = fits(lo, tb, ts) && fits(hi, tb, ts);
                        let cast =
                            ExplicitCast::resolve(&int(sb, ss), &int(tb, ts), Domain::Evm).unwrap();
                        assert_eq!(
                            cast.integer_is_lossless(),
                            Some(expected),
                            "{sb}/{ss} -> {tb}/{ts}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn address_casts_exist_only_on_evm() {
        let addr = Ty::Scalar(Scalar::Address);
        assert_eq!(
            ExplicitCast::resolve(&Ty::U256, &addr, Domain::Evm),
            Some(ExplicitCast::IntegerToAddress { source_bits: 256 })
        );
        assert_eq!(
            ExplicitCast::resolve(&Ty::U256, &addr, Domain::Container),
            None
        );
        assert_eq!(
            ExplicitCast::resolve(&addr, &Ty::uint(64), Domain::Evm),
            Some(ExplicitCast::AddressToInteger { target_bits: 64 })
        );
        assert_eq!(ExplicitCast::resolve(&addr, &Ty::int(256), Domain::Evm), None);
        assert_eq!(
            ExplicitCast::resolve(&Ty::TypedAddress("Pair".into()), &addr, Domain::Evm),
            Some(ExplicitCast::EraseAddressEntity)
        );
    }

    #[test]
    fn fixed_words_require_matching_widths() {
        let pk = Ty::Scalar(Scalar::Pubkey);
        assert!(ExplicitCast::resolve(&Ty::uint(64), &pk, Domain::Evm).is_some());
        assert!(
            ExplicitCast::resolve(&Ty::Scalar(Scalar::BytesN(4)), &Ty::uint(64), Domain::Evm)
                .is_none()
        );
        assert!(ExplicitCast::resolve(&Ty::STRING, &Ty::U256, Domain::Evm).is_none());
    }
}
