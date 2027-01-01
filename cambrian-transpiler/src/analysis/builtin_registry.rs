// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Builtins that pure functions call, with their per-domain signatures.
//!
//! A signature is what the domain's helper actually computes, not what the
//! Cambrian spelling suggests: on EVM every `std::math` helper is a `uint256`
//! function (`abs` / `sign` also have `int256` overloads), so `min(a, b)` on two
//! `u8` values is a `U256`.

use crate::ir::ty::{Scalar, Ty};
use crate::target::Domain;

/// The type of `msg::<field>` (`ns == "msg"`) or `sys::<field>` in a route of
/// `domain`, or `None` when the checker does not type that field there (C17: in
/// the EVM domain every numeric context field is `U256`; the TVM and container
/// domains keep their legacy widths outside the checker, C24).
pub fn context_field_ty(ns: &str, field: &str, domain: Domain) -> Option<Ty> {
    if domain != Domain::Evm {
        return None;
    }
    let address = Ty::Scalar(Scalar::Address);
    Some(match (ns, field) {
        ("msg", "sender") | ("sys", "address" | "origin") => address,
        ("msg", "value" | "timestamp")
        | (
            "sys",
            "now" | "timestamp" | "block_number" | "chainid" | "balance" | "gasprice" | "basefee" | "gas_left"
            | "blobbasefee",
        ) => Ty::U256,
        _ => return None,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MathFn {
    Min,
    Max,
    Clamp,
    MulDiv,
    MulDivMod,
    DivC,
    DivR,
    DivMod,
    MinMax,
    Abs,
    Sign,
    Pow,
    ModPow2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinId {
    Math(MathFn),
    /// `std::str::format(fmt, x)`.
    Format,
    /// `std::str::parse_<T>(s, radix)`.
    Parse {
        bits: u16,
        signed: bool,
    },
    /// `.len()` on a `Vec` or `String`.
    Len,
    /// `String.split(sep)`.
    Split,
    /// `hashOf(args...)`: the keccak256 of the arguments' ABI encoding.
    Hash,
    /// A pure `evm::` intrinsic.
    Evm(EvmFn),
    /// `std::crypto::sha256(s)`: the digest of a `String` or `bytes` as 32 `bytes`.
    Sha256Bytes,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EvmFn {
    /// `evm::ecrecover(hash, v, r, s)`.
    Ecrecover,
    /// `evm::keccak256(x)`: over the ABI encoding, like `hashOf`.
    Keccak256,
    /// The variadic packed-encoding hashes.
    Keccak256Packed,
    Sha256,
    Ripemd160,
    /// `evm::balance(a)`: the ETH balance of an address.
    Balance,
    /// `evm::blockhash(n)`: the hash of a recent block, as a `U256`.
    Blockhash,
    /// `evm::codeSize(a)`: the size of the code at an address (`a.code.length`).
    CodeSize,
    /// `evm::encodeCall(selector, args...)`: `abi.encodeWithSelector` call data.
    EncodeCall,
}

impl EvmFn {
    /// The pure `evm::` intrinsic `name` called with `arity` arguments.
    pub fn of(name: &str, arity: usize) -> Option<Self> {
        let f = match name {
            "ecrecover" => Self::Ecrecover,
            "keccak256" => Self::Keccak256,
            "keccak256Packed" => Self::Keccak256Packed,
            "sha256" => Self::Sha256,
            "ripemd160" => Self::Ripemd160,
            "balance" => Self::Balance,
            "blockhash" => Self::Blockhash,
            "codeSize" => Self::CodeSize,
            "encodeCall" => Self::EncodeCall,
            _ => return None,
        };
        let ok = match f {
            Self::Ecrecover => arity == 4,
            Self::Keccak256 | Self::Balance | Self::Blockhash | Self::CodeSize => arity == 1,
            _ => arity > 0,
        };
        ok.then_some(f)
    }
}

impl BuiltinId {
    pub fn namespaced(namespace: &str, name: &str, arity: usize) -> Option<Self> {
        let id = match namespace {
            "std::math" => Self::Math(match name {
                "min" => MathFn::Min,
                "max" => MathFn::Max,
                "clamp" => MathFn::Clamp,
                "muldiv" => MathFn::MulDiv,
                "muldivmod" => MathFn::MulDivMod,
                "divc" => MathFn::DivC,
                "divr" => MathFn::DivR,
                "divmod" => MathFn::DivMod,
                "minmax" => MathFn::MinMax,
                "abs" => MathFn::Abs,
                "sign" => MathFn::Sign,
                "pow" => MathFn::Pow,
                "modpow2" => MathFn::ModPow2,
                _ => return None,
            }),
            "std::str" if name == "format" => Self::Format,
            "std::str" => {
                let meta = crate::codegen::std_str::parse_str_meta(name)?;
                Self::Parse {
                    bits: meta.bits,
                    signed: meta.signed,
                }
            }
            "std::crypto" if name == "sha256" => Self::Sha256Bytes,
            _ => return None,
        };
        // `format` takes a template and one value per placeholder.
        (id.arity() == arity || id == Self::Format && arity >= 1).then_some(id)
    }

    pub fn method(receiver: &Ty, name: &str, arity: usize) -> Option<Self> {
        let id = match (receiver, name) {
            (Ty::Vec(_) | Ty::Map(..) | Ty::Scalar(Scalar::String | Scalar::Bytes), "len" | "length") => Self::Len,
            (Ty::Scalar(Scalar::String), "split") => Self::Split,
            _ => return None,
        };
        (id.arity() == arity).then_some(id)
    }

    /// Arity excluding a method receiver.
    pub fn arity(self) -> usize {
        match self {
            Self::Math(MathFn::Abs | MathFn::Sign) => 1,
            Self::Math(MathFn::Clamp | MathFn::MulDiv | MathFn::MulDivMod) => 3,
            Self::Math(_) | Self::Format | Self::Parse { .. } => 2,
            Self::Len => 0,
            Self::Split | Self::Sha256Bytes => 1,
            Self::Hash | Self::Evm(_) => panic!("`hashOf` and `evm::` intrinsics have their own arity"),
        }
    }
}

/// Concrete parameter and result types of one call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Ty>,
    pub result: Ty,
}

/// What the checker knows about an argument before choosing an overload.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgShape {
    Unsigned,
    Signed,
    /// An untyped integer literal.
    Literal,
    Other,
}

impl ArgShape {
    pub fn of(ty: &Ty, domain: Domain) -> Self {
        match ty.integer(domain) {
            Some((_, false)) => Self::Unsigned,
            Some((_, true)) => Self::Signed,
            None => Self::Other,
        }
    }
}

/// The signature `id` has in `domain` for arguments of these shapes, or `None`
/// if the domain has no such builtin. Argument types are checked against the
/// result by the caller.
pub fn signature(id: BuiltinId, domain: Domain, args: &[ArgShape]) -> Option<Signature> {
    if domain != Domain::Evm {
        return None;
    }
    let u = Ty::U256;
    let i = Ty::int(256);
    let words = |n: usize| vec![Ty::U256; n];
    let pair = Ty::Tuple(vec![Ty::U256, Ty::U256]);
    Some(match id {
        BuiltinId::Math(MathFn::Abs) => match args.first()? {
            ArgShape::Signed => Signature {
                params: vec![i.clone()],
                result: i,
            },
            _ => Signature {
                params: vec![u.clone()],
                result: u,
            },
        },
        BuiltinId::Math(MathFn::Sign) => match args.first()? {
            ArgShape::Signed => Signature {
                params: vec![i.clone()],
                result: i,
            },
            _ => Signature {
                params: vec![u],
                result: i,
            },
        },
        BuiltinId::Math(MathFn::DivMod | MathFn::MinMax) => Signature {
            params: words(2),
            result: pair,
        },
        BuiltinId::Math(MathFn::MulDivMod) => Signature {
            params: words(3),
            result: pair,
        },
        BuiltinId::Math(m) => {
            let n = BuiltinId::Math(m).arity();
            Signature {
                params: words(n),
                result: u,
            }
        }
        BuiltinId::Format => Signature {
            params: vec![Ty::STRING, u],
            result: Ty::STRING,
        },
        BuiltinId::Parse { bits, signed } => {
            // The EVM helper binds signed values of 128 bits or more as `int256`.
            let value = if signed && bits >= 128 {
                Ty::int(256)
            } else if signed {
                Ty::int(bits)
            } else {
                Ty::uint(bits)
            };
            Signature {
                params: vec![Ty::STRING, u],
                result: Ty::Option(Box::new(value)),
            }
        }
        BuiltinId::Len => Signature {
            params: vec![],
            result: Ty::Scalar(Scalar::Usize),
        },
        BuiltinId::Split => Signature {
            params: vec![Ty::STRING],
            result: Ty::Vec(Box::new(Ty::STRING)),
        },
        BuiltinId::Hash | BuiltinId::Evm(_) | BuiltinId::Sha256Bytes => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spellings_resolve_with_their_arity() {
        assert_eq!(
            BuiltinId::namespaced("std::math", "min", 2),
            Some(BuiltinId::Math(MathFn::Min))
        );
        assert_eq!(BuiltinId::namespaced("std::math", "min", 3), None);
        assert_eq!(BuiltinId::namespaced("std::math", "sqrt", 1), None);
        assert_eq!(
            BuiltinId::namespaced("std::str", "parse_uint", 2),
            Some(BuiltinId::Parse {
                bits: 64,
                signed: false
            })
        );
        assert_eq!(
            BuiltinId::method(&Ty::STRING, "split", 1),
            Some(BuiltinId::Split)
        );
        assert_eq!(BuiltinId::method(&Ty::U256, "len", 0), None);
    }

    #[test]
    fn evm_math_is_uint256_with_signed_overloads_for_abs_and_sign() {
        let min = signature(
            BuiltinId::Math(MathFn::Min),
            Domain::Evm,
            &[ArgShape::Unsigned; 2],
        )
        .unwrap();
        assert_eq!(min.result, Ty::U256);
        assert_eq!(min.params, vec![Ty::U256, Ty::U256]);
        let abs = signature(
            BuiltinId::Math(MathFn::Abs),
            Domain::Evm,
            &[ArgShape::Signed],
        )
        .unwrap();
        assert_eq!(abs.result, Ty::int(256));
        let sign = signature(
            BuiltinId::Math(MathFn::Sign),
            Domain::Evm,
            &[ArgShape::Unsigned],
        )
        .unwrap();
        assert_eq!((sign.params, sign.result), (vec![Ty::U256], Ty::int(256)));
        let divmod = signature(
            BuiltinId::Math(MathFn::DivMod),
            Domain::Evm,
            &[ArgShape::Unsigned; 2],
        )
        .unwrap();
        assert_eq!(divmod.result, Ty::Tuple(vec![Ty::U256, Ty::U256]));
        assert!(signature(
            BuiltinId::Math(MathFn::Min),
            Domain::Container,
            &[ArgShape::Unsigned; 2]
        )
        .is_none());
    }
}
