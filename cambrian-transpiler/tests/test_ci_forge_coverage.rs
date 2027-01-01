// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! CI forge coverage: forge-using test binaries skip silently when `forge` is
//! not on PATH, so every CI job that runs one must install Foundry
//! (`.setup_foundry`) or be listed in `no_foundry_allowed()` with a reason, and
//! every such binary must run in at least one Foundry job.
//! Skips when `.gitlab-ci.yml` is absent (public snapshot).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

/// `(job, test binary)` pairs that run without Foundry on purpose.
fn no_foundry_allowed() -> BTreeMap<(&'static str, &'static str), &'static str> {
    let lean_image = "Lean-image job; forge legs run in the Foundry jobs";
    let mut m = BTreeMap::from([(
        ("test-transpiler-unit", "test_std_evm"),
        "fast no-Foundry job; forge legs run in test-transpiler-full / test-public-*",
    )]);
    for job in ["test-transpiler-lean-build", "test-public-tree-lean-build"] {
        for bin in [
            "test_audit_validator",
            "test_audit_differential",
            "test_audit_phase_m",
            "test_domain_fixture_exec",
            "test_book_audit_fixes",
            "test_audit_report_1225",
            "test_deployment_authority",
            "test_deployment_constructor_parity",
            "test_explicit_invariant_construction",
            "test_hardening_port_fixes",
        ] {
            m.insert((job, bin), lean_image);
        }
    }
    m
}

/// Top-level YAML keys (jobs and `.templates`) with their indented bodies.
fn ci_blocks(ci: &str) -> BTreeMap<String, Vec<String>> {
    let mut blocks = BTreeMap::new();
    let mut cur: Option<String> = None;
    for line in ci.lines() {
        if !line.starts_with(' ') && !line.starts_with('\t') && !line.starts_with('#') {
            cur = line
                .strip_suffix(':')
                .filter(|n| !n.is_empty() && !n.contains(' ') && !n.contains('{'))
                .map(str::to_string);
            if let Some(name) = &cur {
                blocks.insert(name.clone(), Vec::new());
            }
            continue;
        }
        if let Some(name) = &cur {
            blocks.get_mut(name).unwrap().push(line.to_string());
        }
    }
    blocks
}

/// Job body with `extends:`, `!reference [X, ...]` targets and public job
/// scripts inlined.
fn resolved(blocks: &BTreeMap<String, Vec<String>>, name: &str, seen: &mut BTreeSet<String>) -> String {
    if !seen.insert(name.to_string()) {
        return String::new();
    }
    let Some(lines) = blocks.get(name) else {
        return String::new();
    };
    let mut out = lines.join("\n");
    for line in lines {
        let t = line.trim();
        // A public job's commands are in the script it shares with GitHub.
        if let Some(script) = t.strip_prefix("- bash .github/ci/") {
            let path = repo_root().join("release/overlay/.github/ci").join(script);
            out.push('\n');
            out.push_str(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display())));
        }
        if let Some(parent) = t.strip_prefix("extends:") {
            out.push('\n');
            out.push_str(&resolved(blocks, parent.trim(), seen));
        }
        if let Some(i) = t.find("!reference [") {
            let target = t[i + "!reference [".len()..].split(',').next().unwrap_or("").trim();
            out.push('\n');
            out.push_str(&resolved(blocks, target, seen));
        }
    }
    out
}

enum JobRuns {
    /// Whole `cambrian-transpiler` suite; `public` = without private features
    /// (`--no-default-features` or the staged public tree).
    Full { public: bool },
    Bins(BTreeSet<String>),
}

fn job_test_bins(body: &str) -> JobRuns {
    let mut bins = BTreeSet::new();
    for line in body.lines().map(str::trim).filter(|l| !l.starts_with('#')) {
        if line.contains("check-public-tree.sh") && !line.contains("CAMBRIAN_PUBLIC_SKIP_CARGO=1") {
            return JobRuns::Full { public: true };
        }
        if line.contains("cargo test")
            && line.contains("-p cambrian-transpiler")
            && !line.contains("--test ")
            && !line.contains("--lib")
        {
            return JobRuns::Full {
                public: line.contains("--no-default-features"),
            };
        }
        let words: Vec<&str> = line.split_whitespace().collect();
        for w in words.windows(2) {
            if w[0] == "--test" || w[0] == "run" {
                let bin = w[1].trim_matches('"');
                if bin.starts_with("test_") {
                    bins.insert(bin.to_string());
                }
            }
        }
    }
    JobRuns::Bins(bins)
}

/// Forge-using test binaries (direct `forge` calls or the shared
/// `harness/fixture_exec.rs` runner), mapped to whether they compile without private
/// features (no crate-level `#![cfg(feature = ...)]`).
fn forge_test_bins() -> BTreeMap<String, bool> {
    let dir = repo_root().join("cambrian-transpiler/tests");
    std::fs::read_dir(&dir)
        .expect("read tests dir")
        .filter_map(|e| {
            let p = e.ok()?.path();
            if p.extension()? != "rs" {
                return None;
            }
            let src = std::fs::read_to_string(&p).ok()?;
            if !src.contains("Command::new(\"forge\")") && !src.contains("harness/fixture_exec.rs") {
                return None;
            }
            let name = p.file_stem()?.to_str()?.to_string();
            Some((name, !src.contains("#![cfg(feature")))
        })
        .collect()
}

#[test]
fn ci_forge_bins_run_with_foundry() {
    let ci_path = repo_root().join(".gitlab-ci.yml");
    if !ci_path.is_file() {
        eprintln!("skip: .gitlab-ci.yml omitted from public snapshot");
        return;
    }
    let ci = std::fs::read_to_string(&ci_path).expect("read .gitlab-ci.yml");
    let blocks = ci_blocks(&ci);
    let forge_bins = forge_test_bins();
    assert!(!forge_bins.is_empty(), "no forge-using test binaries found");
    let allowed = no_foundry_allowed();

    let mut unguarded = Vec::new();
    let mut seen_allowed = BTreeSet::new();
    let mut covered = BTreeSet::new();
    for job in blocks.keys().filter(|j| j.starts_with("test-")) {
        let body = resolved(&blocks, job, &mut BTreeSet::new());
        let foundry = body.contains("forge --version");
        let runs: BTreeSet<String> = match job_test_bins(&body) {
            JobRuns::Full { public } => forge_bins
                .iter()
                .filter(|(_, ungated)| !public || **ungated)
                .map(|(b, _)| b.clone())
                .collect(),
            JobRuns::Bins(bins) => bins
                .into_iter()
                .filter(|b| forge_bins.contains_key(b))
                .collect(),
        };
        for bin in runs {
            if foundry {
                covered.insert(bin);
            } else if allowed.contains_key(&(job.as_str(), bin.as_str())) {
                seen_allowed.insert((job.clone(), bin));
            } else {
                unguarded.push(format!("{job} runs {bin}"));
            }
        }
    }
    assert!(
        unguarded.is_empty(),
        "CI jobs run forge-using test binaries without Foundry (extend .setup_foundry \
         or add to no_foundry_allowed() with a reason): {unguarded:?}"
    );
    for (job, bin) in allowed.keys() {
        assert!(
            seen_allowed.contains(&(job.to_string(), bin.to_string())),
            "no_foundry_allowed() lists ({job}, {bin}) but that job no longer runs it without Foundry"
        );
    }
    let uncovered: Vec<_> = forge_bins.keys().filter(|b| !covered.contains(*b)).collect();
    assert!(
        uncovered.is_empty(),
        "forge-using test binaries never run in a Foundry CI job: {uncovered:?}"
    );
}
