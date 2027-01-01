// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use std::path::PathBuf;

fn emitted() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/lean_indexed_map/project.lean.yaml");
    let project = Project::load(&path).expect("valid indexed-map fixture");
    LeanBackend::default().gen_project(&project).into_iter()
        .map(|(_, text)| text).collect::<Vec<_>>().join("\n")
}

#[test]
fn indexed_insert_preserves_lookup_receiver() {
    let text = emitted();
    // P11b-6f: the outer map is bound once and the inner map read from it.
    assert!(text.contains("(let __cam_m0 := s.m_outer\n(Cambrian.AddressMap.insert __cam_m0 owner (Cambrian.AddressMap.insert (Cambrian.AddressMap.lookup __cam_m0 owner |>.get!) key value)))"), "{text}");
}

#[test]
fn indexed_chain_preserves_lookup_and_both_updates() {
    let text = emitted();
    // Consecutive writes to `m_outer[owner]` share one read and write-back.
    assert!(text.contains("(Cambrian.AddressMap.insert __cam_m0 owner (Cambrian.AddressMap.insert (Cambrian.AddressMap.insert (Cambrian.AddressMap.lookup __cam_m0 owner |>.get!) key value) other value))"), "{text}");
    assert!(!text.contains("__cam_m1"), "{text}");
}

#[test]
fn indexed_remove_preserves_lookup_receiver() {
    let text = emitted();
    assert!(text.contains("(Cambrian.AddressMap.insert __cam_m0 owner (Cambrian.AddressMap.remove (Cambrian.AddressMap.lookup __cam_m0 owner |>.get!) key))"), "{text}");
}

#[test]
fn indexed_observations_do_not_read_outer_map_or_key_cache() {
    let text = emitted();
    assert!(text.contains("AddressMap.keyExists (Cambrian.AddressMap.lookup s₀.m_outer owner |>.get!) key"), "{text}");
    for expected in [
        "((Cambrian.AddressMap.lookup s₀.m_outer owner |>.get!)).length)",
        "((Cambrian.AddressMap.lookup s₀.m_outer owner |>.get!)).length == 0)",
    ] {
        assert!(text.contains(expected), "missing {expected}: {text}");
    }
}
