// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Resolve type syntax in the scope that declares it, never at the eventual use site.

use super::ty::{DeclarationScope, NominalKind, NominalTypeId, Scalar, Ty};
use crate::ast::{EnumDecl, Program, Record, Type, TypeAlias};
use std::collections::HashSet;

pub struct ScopedTypes<'a> {
    pub program: &'a Program,
    pub scope: DeclarationScope,
}

impl<'a> ScopedTypes<'a> {
    pub fn new(program: &'a Program, scope: DeclarationScope) -> Self {
        Self { program, scope }
    }

    /// `None` for an unknown name, a wrong generic arity or an alias cycle.
    pub fn resolve(&self, ty: &Type) -> Option<Ty> {
        self.resolve_inner(ty, &mut HashSet::new())
    }

    fn resolve_inner(
        &self,
        ty: &Type,
        seen: &mut HashSet<(DeclarationScope, String)>,
    ) -> Option<Ty> {
        match ty {
            Type::Simple(name) => {
                let (aliases, records, enums) = self.declarations()?;
                if let Some(alias) = aliases.iter().find(|alias| alias.name == *name) {
                    let key = (self.scope.clone(), name.clone());
                    if !seen.insert(key.clone()) {
                        return None;
                    }
                    let result = self.resolve_inner(&alias.ty, seen);
                    seen.remove(&key);
                    return result;
                }
                let kind = if records.iter().any(|r| r.name == *name) {
                    Some(NominalKind::Record)
                } else if enums.iter().any(|e| e.name == *name) {
                    Some(NominalKind::Enum)
                } else {
                    None
                };
                if let Some(kind) = kind {
                    return Some(Ty::Nominal(NominalTypeId {
                        scope: self.scope.clone(),
                        kind,
                        name: name.clone(),
                    }));
                }
                if self.scope != DeclarationScope::Program {
                    return ScopedTypes::new(self.program, DeclarationScope::Program)
                        .resolve_inner(ty, seen);
                }
                Scalar::from_name(name).map(Ty::Scalar)
            }
            Type::Generic(name, params) if name == "Address" => {
                let [Type::Simple(entity)] = params.as_slice() else {
                    return None;
                };
                self.resolve_inner(&Type::TypedAddress(entity.clone()), seen)
            }
            Type::Generic(name, params) => {
                let mut params = params
                    .iter()
                    .map(|p| self.resolve_inner(p, seen))
                    .collect::<Option<Vec<_>>>()?;
                match (name.as_str(), params.len()) {
                    ("Vec", 1) => Some(Ty::Vec(Box::new(params.remove(0)))),
                    ("Option", 1) => Some(Ty::Option(Box::new(params.remove(0)))),
                    ("HashMap", 2) => {
                        let v = params.remove(1);
                        Some(Ty::Map(Box::new(params.remove(0)), Box::new(v)))
                    }
                    _ => None,
                }
            }
            Type::Tuple(parts) => Some(Ty::Tuple(
                parts
                    .iter()
                    .map(|p| self.resolve_inner(p, seen))
                    .collect::<Option<_>>()?,
            )),
            Type::TypedAddress(name) => self
                .has_entity(name)
                .then(|| Ty::TypedAddress(name.clone())),
        }
    }

    fn has_entity(&self, name: &str) -> bool {
        self.program.entities.iter().any(|e| e.name == name)
            || self.program.extern_entities.iter().any(|e| e.name == name)
    }

    fn declarations(&self) -> Option<(&'a [TypeAlias], &'a [Record], &'a [EnumDecl])> {
        match &self.scope {
            DeclarationScope::Program => Some((
                &self.program.type_aliases,
                &self.program.records,
                &self.program.enums,
            )),
            DeclarationScope::Entity(name) => self
                .program
                .entities
                .iter()
                .find(|e| e.name == *name)
                .map(|e| {
                    (
                        e.type_aliases.as_slice(),
                        e.records.as_slice(),
                        e.enums.as_slice(),
                    )
                }),
            DeclarationScope::Library(name) => self
                .program
                .libraries
                .iter()
                .find(|l| l.name == *name)
                .map(|l| (l.type_aliases.as_slice(), &[][..], &[][..])),
        }
    }

    /// The view from the scope that declares `id`.
    pub fn at(&self, id: &NominalTypeId) -> Self {
        ScopedTypes::new(self.program, id.scope.clone())
    }

    pub fn record(&self, id: &NominalTypeId) -> Option<&'a Record> {
        if id.kind != NominalKind::Record {
            return None;
        }
        self.at(id)
            .declarations()?
            .1
            .iter()
            .find(|r| r.name == id.name)
    }

    pub fn enumeration(&self, id: &NominalTypeId) -> Option<&'a EnumDecl> {
        if id.kind != NominalKind::Enum {
            return None;
        }
        self.at(id)
            .declarations()?
            .2
            .iter()
            .find(|e| e.name == id.name)
    }

    /// Field types of a record, resolved in the record's own scope.
    pub fn record_fields(&self, id: &NominalTypeId) -> Option<Vec<(String, Ty)>> {
        let record = self.record(id)?;
        let view = self.at(id);
        record
            .fields
            .iter()
            .map(|f| Some((f.name.clone(), view.resolve(&f.ty)?)))
            .collect()
    }

    /// Payload types of an enum variant, resolved in the enum's own scope.
    pub fn variant_fields(&self, id: &NominalTypeId, variant: &str) -> Option<Vec<Ty>> {
        let decl = self.enumeration(id)?;
        let view = self.at(id);
        decl.variants
            .iter()
            .find(|v| v.name == variant)?
            .fields
            .iter()
            .map(|t| view.resolve(t))
            .collect()
    }

    /// Whether a record or enum (transitively) holds a `HashMap`.
    pub fn is_memory_value(&self, ty: &Ty) -> bool {
        self.memory_inner(ty, &mut HashSet::new())
    }

    fn memory_inner(&self, ty: &Ty, visiting: &mut HashSet<NominalTypeId>) -> bool {
        match ty {
            Ty::Map(..) => false,
            Ty::Vec(t) | Ty::Option(t) => self.memory_inner(t, visiting),
            Ty::Tuple(ts) => ts.iter().all(|t| self.memory_inner(t, visiting)),
            Ty::Scalar(_) | Ty::TypedAddress(_) => true,
            Ty::Nominal(id) => {
                if !visiting.insert(id.clone()) {
                    return true;
                }
                let fields: Option<Vec<Ty>> = match id.kind {
                    NominalKind::Record => self
                        .record_fields(id)
                        .map(|fs| fs.into_iter().map(|(_, t)| t).collect()),
                    NominalKind::Enum => self.enumeration(id).and_then(|decl| {
                        let view = self.at(id);
                        decl.variants
                            .iter()
                            .flat_map(|v| v.fields.iter())
                            .map(|t| view.resolve(t))
                            .collect()
                    }),
                };
                let ok = fields.is_some_and(|fs| fs.iter().all(|t| self.memory_inner(t, visiting)));
                visiting.remove(id);
                ok
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source() -> Program {
        crate::ProgramParser::new()
            .parse(
                r#"
            record Row { value: u8 }
            record Bag { m: HashMap<address, u64> }
            enum Shape { Dot, Boxed(Bag) }
            type Word = u16
            type Outer = Word
            library Lib { type Word = u8 }
            entity Probe { record Row { enabled: bool } m_dummy: u64 {} }
        "#,
            )
            .unwrap()
    }

    #[test]
    fn records_keep_their_declaring_scope() {
        let program = source();
        let global = ScopedTypes::new(&program, DeclarationScope::Program);
        let local = ScopedTypes::new(&program, DeclarationScope::Entity("Probe".into()));
        let g = global.resolve(&Type::Simple("Row".into())).unwrap();
        let l = local.resolve(&Type::Simple("Row".into())).unwrap();
        assert_ne!(g, l);
        assert_eq!(
            global
                .record_fields(match &g {
                    Ty::Nominal(id) => id,
                    _ => unreachable!(),
                })
                .unwrap(),
            vec![("value".into(), Ty::uint(8))]
        );
        assert_eq!(
            local
                .record_fields(match &l {
                    Ty::Nominal(id) => id,
                    _ => unreachable!(),
                })
                .unwrap(),
            vec![("enabled".into(), Ty::BOOL)]
        );
    }

    #[test]
    fn aliases_resolve_in_their_scope_and_fall_back_to_program() {
        let program = source();
        let library = ScopedTypes::new(&program, DeclarationScope::Library("Lib".into()));
        assert_eq!(
            library.resolve(&Type::Simple("Word".into())),
            Some(Ty::uint(8))
        );
        assert_eq!(
            library.resolve(&Type::Simple("Outer".into())),
            Some(Ty::uint(16))
        );
        assert_eq!(library.resolve(&Type::Simple("Missing".into())), None);
    }

    #[test]
    fn alias_cycles_and_bad_generics_do_not_resolve() {
        let mut program = source();
        program.type_aliases.push(TypeAlias {
            name: "A".into(),
            ty: Type::Simple("B".into()),
            span: crate::ast::Span::none(),
        });
        program.type_aliases.push(TypeAlias {
            name: "B".into(),
            ty: Type::Simple("A".into()),
            span: crate::ast::Span::none(),
        });
        let global = ScopedTypes::new(&program, DeclarationScope::Program);
        assert_eq!(global.resolve(&Type::Simple("A".into())), None);
        assert_eq!(global.resolve(&Type::Generic("Vec".into(), vec![])), None);
        assert_eq!(global.resolve(&Type::TypedAddress("Nobody".into())), None);
        assert_eq!(
            global.resolve(&Type::TypedAddress("Probe".into())),
            Some(Ty::TypedAddress("Probe".into()))
        );
    }

    #[test]
    fn maps_inside_nominal_types_are_not_memory_values() {
        let program = source();
        let global = ScopedTypes::new(&program, DeclarationScope::Program);
        let shape = global.resolve(&Type::Simple("Shape".into())).unwrap();
        let row = global.resolve(&Type::Simple("Row".into())).unwrap();
        assert!(!global.is_memory_value(&shape));
        assert!(global.is_memory_value(&Ty::Vec(Box::new(row))));
    }
}
