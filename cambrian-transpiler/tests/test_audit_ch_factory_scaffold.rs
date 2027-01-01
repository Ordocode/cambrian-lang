// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! CH factory scaffolding — deterministic-mode constructor guards (WP-B/C).

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use std::fs;
use std::path::PathBuf;

use cambrian_transpiler::codegen::{EvmSolidityBackend, OutputBackend, gen_evm_solidity_opts};
use cambrian_transpiler::project::Project;
use cambrian_transpiler::{ast, ProgramParser};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

fn governor_project_sol() -> String {
    let yaml = repo_root().join("examples/governor/project.yaml");
    let project = Project::load(&yaml).unwrap_or_else(|e| panic!("load {}: {e}", yaml.display()));
    let backend = EvmSolidityBackend {
        deterministic_addresses: project.config.resolved_deterministic_addresses(),
    };
    let files: Vec<(String, String)> = backend.gen_project(&project);
    files
        .into_iter()
        .find(|(p, _): &(String, String)| p.contains("_project.sol"))
        .map(|(_, c)| c)
        .expect("combined project sol")
}

#[test]
fn ch_factory_zero_check_emitted() {
    let combined = governor_project_sol();
    assert!(
        combined.contains("require(factory_ != address(0), \"zero factory\")"),
        "deterministic ctor must reject zero factory address:\n{combined}"
    );
}

#[test]
fn ch_constructor_payable_by_default() {
    let combined = governor_project_sol();
    assert!(
        combined.contains("constructor(address factory_) payable"),
        "default project must keep payable constructor for deploy-with-value:\n{combined}"
    );
}

#[test]
fn ch_constructor_non_payable_when_flag_false() {
    let work = std::env::temp_dir().join(format!(
        "cambrian-ch-wpc-{}-{}",
        std::process::id(),
        "ctor"
    ));
    let _ = fs::remove_dir_all(&work);
    fs::create_dir_all(&work).expect("mkdir work");
    fs::write(
        work.join("token.cam"),
r"entity RehearsalToken {
    routes {
        #[factory_only]
        constructor() => []
    }
    m_supply: U256 {
        in constructor() => 0
    }
}
",
    )
    .expect("write cam");
    fs::write(
        work.join("project.yaml"),
        r"name: ch-wpc
target: evm
output_dir: build/
deterministic_addresses: true
evm:
  allow_constructor_payable: false
sources:
  - token.cam
",
    )
    .expect("write yaml");

    let project =
        Project::load(&work.join("project.yaml")).expect("load wp-c project");
    assert!(!project.config.resolved_evm().allow_constructor_payable());

    let sol = gen_evm_solidity_opts(&project.merged, true, false);
    assert!(
        !sol.contains("constructor(address factory_) payable"),
        "flag false must omit payable on deterministic constructor:\n{sol}"
    );
    assert!(
        sol.contains("constructor(address factory_) {"),
        "constructor must still emit:\n{sol}"
    );
    assert!(
        sol.contains("create2(0, add(_cam_initcode, 32), mload(_cam_initcode), 0)")
            && !sol.contains("callvalue()"),
        "nonpayable CREATE2 must not forward value:\n{sol}"
    );
    assert_eq!(sol.matches("function deployRehearsalToken() external returns (address)").count(), 2,
        "both factory and interface must reject value: {sol}");
    assert!(!sol.contains("value: 0"));

    let _ = fs::remove_dir_all(&work);
}

/// `evm.allow_constructor_payable` on the real emitted factory: `false` rejects
/// value at the deploy boundary, `true` forwards it.
#[test]
fn constructor_payable_policy_holds_in_forge() {
    if !fixture_exec::require_forge("nonpayable_deployment") {
        return;
    }
    for (payable, probe) in [(false, "NonpayableBoundary.t.sol"), (true, "PayableBoundary.t.sol")] {
        let dir = fixture_exec::scratch_copy("nonpayable_deployment", probe);
        if payable {
            let yaml = fixture_exec::fixture_text("nonpayable_deployment", "project.yaml");
            assert!(yaml.contains("allow_constructor_payable: false"));
            fs::write(
                dir.join("project.yaml"),
                yaml.replace("allow_constructor_payable: false", "allow_constructor_payable: true"),
            )
            .unwrap();
        }
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        fixture_exec::prepare_forge(&build, "nonpayable_deployment", &[probe]);
        fixture_exec::assert_forge_passes(&build, &["--fuzz-runs", "256", "-vv"]);
    }
}

// P4 (SL-30, C14): `CambrianFactory` keeps entity creation code in immutable
// code pages instead of its own runtime, so every deterministic factory stays
// under EIP-170 while CREATE2 addresses stay the same.

fn emitted() -> String {
    let mut program = ProgramParser::new()
        .parse(
            r#"
entity Parent {
    identity id: U256
    routes { #[factory_only] constructor() => [] }
}
entity Child {
    identity parent: address
    identity id: U256
    routes { #[factory_only] constructor(value: U256) from parent : throw 700 => [] }
    m_value: U256 { in constructor(value) => value }
}
"#,
        )
        .unwrap();
    ast::normalize_program_types(&mut program);
    EvmSolidityBackend {
        deterministic_addresses: true,
    }
    .gen_program(&program)
}

fn factory_body(sol: &str) -> &str {
    sol.split("contract CambrianFactory {").nth(1).expect("factory contract")
}

fn deploy_child(sol: &str) -> &str {
    factory_body(sol)
        .split("function deployChild(")
        .nth(1)
        .unwrap()
        .split("function predictChild(")
        .next()
        .unwrap()
}

#[test]
fn deploy_and_prediction_load_identical_stored_creation_bytes() {
    let sol = emitted();
    let deploy = deploy_child(&sol);
    let predict = factory_body(&sol).split("function predictChild(").nth(1).unwrap();
    assert!(deploy.contains("_loadCreationCode(keccak256(\"Child\"))"), "{deploy}");
    assert!(predict.contains("_loadCreationCode(keccak256(\"Child\"))"), "{predict}");
    assert!(!deploy.contains("type(Child).creationCode"), "{deploy}");
    assert!(!predict.contains("type(Child).creationCode"), "{predict}");
    assert!(!deploy.contains("new Child"), "{deploy}");
    assert!(deploy.contains("create2("), "{deploy}");
    assert!(deploy.contains("abi.encode(address(this), parent_, id_)"), "{deploy}");
    assert_eq!(
        deploy.matches("_loadCreationCode(").count(),
        1,
        "deploy loads the pages once:\n{deploy}"
    );
}

#[test]
fn factory_constructor_is_the_only_creation_code_source() {
    let sol = emitted();
    assert!(sol.contains("contract __CamCreationCodePage"));
    let factory = factory_body(&sol);
    let constructor = factory.split("    function ").next().unwrap();
    assert!(constructor.contains("_storeCreationCode(keccak256(\"Parent\"), type(Parent).creationCode)"));
    assert!(constructor.contains("_storeCreationCode(keccak256(\"Child\"), type(Child).creationCode)"));
    assert!(!factory.split("    function ").skip(1).any(|s| s.contains(".creationCode")));
    assert!(factory.contains("mapping(bytes32 => address[]) private _creationPages"));
}

#[test]
fn pages_are_bounded_and_loads_bind_the_exact_payload() {
    let sol = emitted();
    assert!(sol.contains("length <= 24575"));
    assert!(sol.contains("return(add(page, 32), add(length, 1))"));
    assert!(sol.contains("extcodecopy("));
    assert!(sol.contains("keccak256(code) == _creationHashes[key]"));
    assert!(sol.contains("offset == code.length"));
}

#[test]
fn authority_and_preregistration_precede_root_create2() {
    let sol = emitted();
    let deploy = deploy_child(&sol);
    let auth = deploy
        .find("require((msg.sender == parent_), \"throw(700)\")")
        .unwrap_or_else(|| panic!("{deploy}"));
    let register = deploy.find("isDeployed[_predicted] = true").unwrap();
    let create = deploy
        .find("create2(")
        .expect("root factory must remain the CREATE2 deployer");
    assert!(auth < register && register < create, "{deploy}");
    assert!(deploy.contains("returndatacopy("));
    assert!(deploy.contains("_instance.initialize(value)"));
}

/// The fixture's `LargeInit` creation code spans several pages: the factory
/// reassembles it byte for byte, predicts and deploys the same address,
/// forwards value only to the instance, and rolls back a failed nested deploy.
#[test]
fn factory_code_pages_execute_under_forge() {
    if !fixture_exec::require_forge("factory_code_storage") {
        return;
    }
    let dir = fixture_exec::scratch_copy("factory_code_storage", "pages");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "factory_code_storage", &["Storage.t.sol"]);
    assert_forge_sizes(&build);
    fixture_exec::assert_forge_passes(&build, &["-vv"]);
}

/// Governor's factory was 26,219 B of runtime on `main`, over EIP-170, because
/// it embedded every entity's creation code (C14).
#[test]
fn governor_factory_fits_eip170() {
    if !fixture_exec::require_forge("governor sizes") {
        return;
    }
    let work = std::env::temp_dir().join(format!("cambrian-p4-governor-{}", std::process::id()));
    let _ = fs::remove_dir_all(&work);
    fs::create_dir_all(&work).expect("mkdir work");
    for entry in fs::read_dir(repo_root().join("examples/governor")).expect("read governor") {
        let path = entry.expect("entry").path();
        if path.is_file() {
            fs::copy(&path, work.join(path.file_name().unwrap())).expect("copy");
        }
    }
    fixture_exec::transpile(&work, "project.yaml");
    let build = work.join("build");
    fixture_exec::prepare_forge(&build, "factory_code_storage", &[]);
    assert_forge_sizes(&build);
    let _ = fs::remove_dir_all(&work);
}

fn assert_forge_sizes(build: &std::path::Path) {
    let out = std::process::Command::new("forge")
        .args(["build", "--sizes"])
        .current_dir(build)
        .output()
        .expect("run forge build");
    assert!(
        out.status.success(),
        "contracts in {} must fit EIP-170 / EIP-3860:\n{}{}",
        build.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
