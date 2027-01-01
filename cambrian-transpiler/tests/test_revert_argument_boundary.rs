// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::{project::Project, codegen::{EvmSolidityBackend, OutputBackend}};
use std::path::PathBuf;

#[test]
fn expected_revert_never_wraps_factory_prediction_arguments() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/revert_argument_boundary/project.yaml");
    let project = Project::load(&path).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let sol = &files.iter().find(|(p, _)| p.ends_with("Rejector.t.sol")).unwrap().1;
    let expectations = sol.split("vm.expectRevert(").skip(1).collect::<Vec<_>>();
    assert_eq!(expectations.len(), 4);
    for expectation in expectations {
        let after = expectation.split_once(";\n").unwrap().1;
        let call = after.lines().find(|line| !line.contains("vm.stopPrank") && !line.trim().is_empty()).unwrap();
        assert!(!call.contains("predictAddressPeer"), "prediction consumed the expected revert: {call}");
        assert!(
            ["_cam_expect_", "_cam_init_arg_", "_cam_init_id_"].iter().any(|p| call.contains(p)),
            "expected materialized arguments: {call}"
        );
    }
}
