// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Checked IR over the repository corpus (P2a).
//!
//! Every constant and every selected pure function of every input that passes
//! validation must check. On every input the EVM compatibility check admits,
//! every checked integer / `bool` / `address` `let` slot must have the Solidity
//! type the legacy printer declares for it.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use cambrian_transpiler::codegen::{EvmSolidityBackend, OutputBackend};
use cambrian_transpiler::ir::checked::{check_program, CheckedFn, Rejection, TypedProgram};
use cambrian_transpiler::ir::ty::{Scalar, Ty};
use cambrian_transpiler::project::Project;
use cambrian_transpiler::target::Domain;
use cambrian_transpiler::validate::Severity;

const ROOTS: &[&str] = &[
    "contracts",
    "examples",
    "stdlib",
    "cambrian-predict/fixtures",
    "cambrian-transpiler/tests",
];
const SKIP_SUFFIXES: &[&str] = &[".test.cam", ".fuzz.cam", ".invariant.cam"];

/// Functions the checker rejects on EVM because their EVM meaning is ill-typed:
/// `main` prints a bare `parse_*` value (`uint256` / `int256`) into an `Option`
/// return, which solc rejects. `(input, owner)`.
const EXPECTED_ERRORS: &[(&str, &str)] = &[
    // `parse_*` outside a `match` subject is typed since P11b-6f (its Solidity
    // refusal is validation), so `l5_str_parse` checks cleanly.
    ("contracts/batch1_an.cam", "Batch1AN::getBalance"),
    ("contracts/multisig.cam", "set_confirmed"),
    ("contracts/multisig.cam", "MultisigWallet::getTransactions"),
    // A digest returned as `u64`; the project targets Lean (L13).
    (
        "cambrian-transpiler/tests/audit/validator/std_val_004_std_crypto_lean.yaml",
        "StdCryptoLeanProbe::hash",
    ),
    // `sys::blockNumber` is `U256`, like `sys::block_number`; frozen corpus (R1).
    (
        "cambrian-predict/fixtures/predictable-corpus/sys_chainid_blocknum/project.pop.yaml",
        "SysIds::getb",
    ),
    // `address_of Other(1)` passes an identity argument `Other` does not
    // have; the checker types `address_of` in routes too.
    ("cambrian-transpiler/tests/audit/fixtures/val_e16_address_of.yaml", "AddressOfProbe::who"),
    ("cambrian-transpiler/tests/audit/fixtures/val_e16_address_of_det_control.yaml", "AddressOfProbe::who"),
    // X01 on the Solidity core only; these projects target Lean.
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_u64"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_u256"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_addr"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_bool"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_str"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_bytes"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_vec"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_opt"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_rec"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "uw_enum"),
    ("cambrian-predict/fixtures/predictable-corpus/e5_let_some_pure/project.pop.yaml", "deref_of"),
    ("cambrian-predict/fixtures/predictable-corpus/l4_let_none/project.pop.yaml", "guarded"),
];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().unwrap().to_string_lossy();
        if p.is_dir() {
            if !matches!(name.as_ref(), "build" | "out" | "lib" | ".lake" | "target") {
                walk(&p, out);
            }
        } else {
            out.push(p);
        }
    }
}

/// Units of `tests/hardening_fixtures.tsv`: their outcomes, refusals included,
/// are pinned by `test_hardening_fixtures`, not here. The public snapshot omits
/// the table together with those units.
fn hardening_units(root: &Path) -> std::collections::BTreeSet<PathBuf> {
    let table = root.join("cambrian-transpiler/tests/hardening_fixtures.tsv");
    let text = fs::read_to_string(table).unwrap_or_default();
    text.lines()
        .skip(1)
        .filter_map(|l| l.split('\t').next())
        .filter(|u| !u.starts_with("dir:"))
        .map(|u| root.join(u))
        .collect()
}

fn inputs() -> Vec<PathBuf> {
    let root = repo();
    let mut files = Vec::new();
    for r in ROOTS {
        walk(&root.join(r), &mut files);
    }
    let ported = hardening_units(&root);
    files
        .into_iter()
        .filter(|p| !ported.contains(p))
        .filter(|p| {
            let name = p.file_name().unwrap().to_string_lossy();
            if name.ends_with(".yaml") || name.ends_with(".yml") {
                fs::read_to_string(p).is_ok_and(|t| t.lines().any(|l| l.starts_with("sources:")))
            } else {
                (p.starts_with(root.join("contracts"))
                    || p.starts_with(root.join("cambrian-transpiler/tests/fixtures/checked_ir")))
                    && name.ends_with(".cam")
                    && !SKIP_SUFFIXES.iter().any(|s| name.ends_with(s))
            }
        })
        .collect()
}

fn sol_spelling(ty: &Ty) -> Option<String> {
    Some(match ty {
        Ty::Scalar(Scalar::UInt(256) | Scalar::Usize) => "uint256".into(),
        Ty::Scalar(Scalar::UInt(n)) => format!("uint{n}"),
        Ty::Scalar(Scalar::Int(n)) => format!("int{n}"),
        Ty::Scalar(Scalar::Bool) => "bool".into(),
        Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => "address".into(),
        _ => return None,
    })
}

/// `(type, name)` of every local declaration in the body of `function <name>(`.
fn legacy_declarations(sol: &str, f: &CheckedFn) -> Option<Vec<(String, String)>> {
    let lines: Vec<&str> = sol.lines().collect();
    let header = format!("function {}(", f.name);
    let start = lines
        .iter()
        .position(|l| l.trim_start().starts_with(&header))?;
    let indent = lines[start].len() - lines[start].trim_start().len();
    let close = format!("{}}}", " ".repeat(indent));
    let mut out = Vec::new();
    for line in &lines[start + 1..] {
        if *line == close {
            break;
        }
        let Some((lhs, _)) = line.trim().split_once(" = ") else {
            continue;
        };
        let lhs = lhs.trim_start_matches('(');
        let parts: Vec<&str> = lhs.split(' ').collect();
        if parts.len() >= 2 && !lhs.contains(',') {
            let name = parts[parts.len() - 1];
            let ty = parts[..parts.len() - 1].join(" ");
            out.push((ty, name.to_owned()));
        }
    }
    Some(out)
}

fn renamed(decl: &str, name: &str) -> bool {
    decl == name
        || decl
            .strip_prefix(name)
            .and_then(|r| r.strip_prefix('_'))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

#[derive(Default)]
struct Tally {
    inputs: usize,
    invalid: usize,
    evm_inputs: usize,
    constants: usize,
    checked: BTreeMap<String, ()>,
    unselected: BTreeMap<String, usize>,
    lets_compared: usize,
    expected_seen: usize,
    printer_panics: Vec<String>,
    failures: Vec<String>,
    routes: usize,
    unselected_routes: BTreeMap<&'static str, usize>,
}

fn compare_lets(rel: &str, typed: &TypedProgram, sol: &str, t: &mut Tally) {
    for f in &typed.pure_fns {
        if f.let_bindings.is_empty() {
            continue;
        }
        let Some(decls) = legacy_declarations(sol, f) else {
            t.failures
                .push(format!("{rel}: `{}` not found in emitted Solidity", f.name));
            continue;
        };
        let mut cursor = 0;
        for b in &f.let_bindings {
            let binding = &f.bindings[b.0 as usize];
            let Some(found) = decls[cursor..]
                .iter()
                .position(|(_, n)| renamed(n, &binding.name))
            else {
                t.failures.push(format!(
                    "{rel}: `{}`: no declaration of `{}`",
                    f.name, binding.name
                ));
                continue;
            };
            let (legacy_ty, _) = &decls[cursor + found];
            cursor += found + 1;
            let Some(ours) = sol_spelling(&binding.ty) else {
                continue;
            };
            t.lets_compared += 1;
            if *legacy_ty != ours {
                t.failures.push(format!(
                    "{rel}: `{}`: `let {}` is `{legacy_ty}` on main, `{}` (`{ours}`) in the checked IR",
                    f.name, binding.name, binding.ty
                ));
            }
        }
    }
}

#[test]
fn corpus_constants_and_selected_pure_fns_check_and_match_main_let_slots() {
    let root = repo();
    let mut t = Tally::default();
    for path in inputs() {
        let rel = path.strip_prefix(&root).unwrap().display().to_string();
        let is_project = !rel.ends_with(".cam");
        let Ok(project) = (if is_project {
            Project::load(&path)
        } else {
            Project::load_single_file(&path)
        }) else {
            t.invalid += 1;
            continue;
        };
        t.inputs += 1;
        let program = &project.merged;
        let diags = cambrian_transpiler::validate::validate(program);
        if diags.iter().any(|d| d.severity == Severity::Error) {
            t.invalid += 1;
            continue;
        }
        let typed = check_program(program, Domain::Evm);
        t.constants += typed.constants.len();
        for f in &typed.pure_fns {
            t.checked
                .insert(format!("{:?}::{}::{:?}", f.library, f.name, f.body.ty), ());
        }
        for u in &typed.unselected {
            let reason = match &u.reason {
                Rejection::StorageSignature => "storage signature".to_owned(),
                Rejection::Form(f) => (*f).to_owned(),
            };
            *t.unselected.entry(reason).or_default() += 1;
        }
        t.routes += typed.routes.len();
        for u in &typed.unselected_routes {
            *t.unselected_routes.entry(u.reason).or_default() += 1;
        }
        for e in &typed.errors {
            if EXPECTED_ERRORS.contains(&(rel.as_str(), e.owner.as_str())) {
                t.expected_seen += 1;
                continue;
            }
            t.failures.push(format!(
                "{rel}: `{}`: {} at {:?}",
                e.owner, e.message, e.span
            ));
        }
        if typed.pure_fns.iter().all(|f| f.let_bindings.is_empty()) {
            continue;
        }
        let backend = EvmSolidityBackend {
            deterministic_addresses: true,
        };
        let mut project = project;
        cambrian_transpiler::desugar::desugar_properties(&mut project.merged);
        // Lean-only fixtures can make the legacy printer panic; there is no
        // declaration to compare against then.
        let Ok(files) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            backend.gen_project(&project)
        })) else {
            t.printer_panics.push(rel);
            continue;
        };
        t.evm_inputs += 1;
        let sol: String = files
            .into_iter()
            .filter(|(p, _)| p.ends_with(".sol"))
            .map(|(_, c)| c)
            .collect::<Vec<_>>()
            .join("\n");
        compare_lets(&rel, &typed, &sol, &mut t);
    }
    eprintln!(
        "inputs {} (invalid {}), inputs with let slots compared {}, constants {}, distinct checked pure fns {}, lets compared {}",
        t.inputs,
        t.invalid,
        t.evm_inputs,
        t.constants,
        t.checked.len(),
        t.lets_compared
    );
    eprintln!("unselected: {:?}", t.unselected);
    eprintln!(
        "checked routes {}, unselected routes: {:?}",
        t.routes, t.unselected_routes
    );
    eprintln!(
        "legacy EVM printer panicked (not compared): {:?}",
        t.printer_panics
    );
    assert!(t.inputs > 300, "corpus walk found only {} inputs", t.inputs);
    assert!(t.lets_compared > 0);
    // The public snapshot omits some of these inputs (`cambrian-predict/`).
    let present = EXPECTED_ERRORS.iter().filter(|(input, _)| root.join(input).exists());
    assert_eq!(
        t.expected_seen,
        present.count(),
        "an expected checker error no longer occurs"
    );
    assert!(
        t.failures.is_empty(),
        "{} failures:\n{}",
        t.failures.len(),
        t.failures.join("\n")
    );
}
