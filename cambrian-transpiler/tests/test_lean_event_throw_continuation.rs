// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;

use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;

fn generated() -> HashMap<String, String> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/event_throw_continuation/project.yaml");
    let project = Project::load(&path).expect("load event/throw fixture");
    LeanBackend::default().gen_project(&project).into_iter().collect()
}

#[test]
fn throw_continuation_keeps_event_assertions_in_prop() {
    let files = generated();
    let spec = &files["Cambrian/Generated/EventContinuationSpec.lean"];
    assert!(spec.contains("EventContinuation_Observed"), "{spec}");
    assert!(spec.contains("(thrown_0 = Cambrian.ThrowCode.ofNat 104) ∧ ("), "{spec}");
    assert!(!spec.contains("(thrown_0 = Cambrian.ThrowCode.ofNat 104) && ("), "{spec}");
    assert!(spec.contains("__e0 ∧ __e1"), "{spec}");
}

#[test]
fn event_throw_continuation_lake_build() {
    if std::env::var("CAMBRIAN_TEST_LEAN_BUILD").as_deref() != Ok("1") {
        return;
    }
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("cam-event-throw-{}-{stamp}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    for (relative, content) in generated() {
        let path = dir.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, content).unwrap();
    }
    let output = Command::new("lake").arg("build").current_dir(&dir)
        .output().expect("CAMBRIAN_TEST_LEAN_BUILD=1 requires lake");
    std::fs::write(dir.join("build.stdout.log"), &output.stdout).unwrap();
    std::fs::write(dir.join("build.stderr.log"), &output.stderr).unwrap();
    assert!(output.status.success(), "retained {}\n{}\n{}", dir.display(),
        String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    eprintln!("event/throw fixture retained at {}", dir.display());
}
