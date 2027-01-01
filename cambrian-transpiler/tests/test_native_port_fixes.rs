#![cfg(feature = "rust-targets")]
// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Native (`--target native`) defects the `cambrian-hardening` port found,
//! observed by running the generated routes: each case transpiles a source
//! with the CLI, appends a `main` that calls the generated `route_*`
//! functions, and `cargo run`s the result against `cambrian-runtime`.
//! Refusals are checked on the CLI's exit code and diagnostic.

use std::path::{Path, PathBuf};
use std::process::Command;

fn transpiler_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cambrian-transpiler"))
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../build/tests/native-port-fixes")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Transpile `source` for `--target native`; the generated `lib.rs`.
fn native_lib(name: &str, source: &str) -> (PathBuf, String) {
    let dir = scratch(name);
    let input = dir.join("source.cam");
    std::fs::write(&input, source).unwrap();
    let out = Command::new(transpiler_bin())
        .arg(&input)
        .args(["--target", "native", "-o"])
        .arg(dir.join("gen"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{name}: transpile failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lib = std::fs::read_to_string(dir.join("gen/src/lib.rs")).unwrap();
    (dir, lib)
}

/// Run the generated routes of `source` under `main` (a Rust `fn main`).
fn run_native(name: &str, source: &str, main: &str) {
    let (dir, lib) = native_lib(name, source);
    let krate = dir.join("crate");
    std::fs::create_dir_all(krate.join("src")).unwrap();
    let runtime = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../cambrian-runtime")).unwrap();
    std::fs::write(
        krate.join("Cargo.toml"),
        format!(
            "[package]\nname = \"native-port-{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n[workspace]\n[dependencies]\ncambrian-runtime = {{ path = {:?} }}\nanyhow = \"1\"\nbincode = \"1\"\nserde = {{ version = \"1\", features = [\"derive\"] }}\nserde_json = \"1\"\n",
            runtime.display().to_string()
        ),
    )
    .unwrap();
    std::fs::write(krate.join("src/main.rs"), format!("{lib}\n{main}\n")).unwrap();
    let out = Command::new("cargo")
        .args(["run", "--offline", "--quiet"])
        .env("CARGO_TARGET_DIR", dir.parent().unwrap().join("target"))
        .current_dir(&krate)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{name}: generated routes failed:\n{}\n--- lib.rs ---\n{lib}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("NATIVE_ORACLE_OK"), "{name}: main did not finish");
}

/// `source` must be refused for `--target native` (with and without
/// `--check`) by one `code` error whose message contains `message`, and no
/// output may be written.
fn refused(name: &str, source: &str, code: &str, message: &str) {
    for check in [false, true] {
        let dir = scratch(&format!("{name}-{check}"));
        let input = dir.join("source.cam");
        std::fs::write(&input, source).unwrap();
        let output = dir.join("gen");
        let mut cmd = Command::new(transpiler_bin());
        cmd.arg(&input).args(["--target", "native", "--diagnostic-format", "json", "-o"]).arg(&output);
        if check {
            cmd.arg("--check");
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {}", String::from_utf8_lossy(&out.stdout));
        let envelope: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let errors: Vec<_> = envelope["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|d| d["severity"] == "error")
            .collect();
        assert_eq!(errors.len(), 1, "{name}: {envelope}");
        assert_eq!(errors[0]["code"], code, "{name}: {envelope}");
        assert!(errors[0]["message"].as_str().unwrap().contains(message), "{name}: {envelope}");
        assert!(!output.exists(), "{name}: refused source must not publish output");
    }
}

const PANICS_IN_CAMCAST: &str = r#"
fn rejected<T>(result: std::thread::Result<T>) {
    let error = result.err().expect("out-of-range conversion must panic");
    let text = error.downcast_ref::<String>().map(String::as_str)
        .or_else(|| error.downcast_ref::<&str>().copied()).unwrap_or("");
    assert!(text.contains("CamCast:"), "unrelated failure: {text}");
}
fn ret<T: for<'de> Deserialize<'de>>(r: Result<RouteOutput>) -> T {
    let (v,): (T,) = bincode::deserialize(&r.unwrap().return_value.unwrap()).unwrap();
    v
}
"#;

/// Integer literals wider than `u128` in typed arithmetic were printed as
/// bare Rust literals (`integer literal is too large`); a `u128`-sized one
/// handed to `CamCast` was inferred as `i32`.
#[test]
fn native_wide_literals_keep_their_value() {
    let binary = format!("0b1{}", "0".repeat(128));
    let source = format!(
        r#"entity Host{{routes{{
        view decimal(value:U256)->U256=>[return(value+340282366920938463463374607431768211456)]
        view hex(value:U256)->U256=>[return(value+0x100000000000000000000000000000000)]
        view binary(value:U256)->U256=>[return(value+{binary})]
        view primitive(value:U256)->U256=>[return(value+4294967296)]
        view word()->U256=>[return(340282366920938463463374607431768211456)]
        view large()->U256=>[return(18446744073709551616)]
    }}stored:u64=0{{}}}}"#
    );
    run_native(
        "wide-literals",
        &source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    let state = CamData::from_payload(&HostState {{ stored: 0 }}, true);
    let input = CamData::input(None, &(U256::new(0, 7),));
    assert_eq!(ret::<U256>(route_decimal(&state, &input)), U256::new(1, 7));
    assert_eq!(ret::<U256>(route_hex(&state, &input)), U256::new(1, 7));
    assert_eq!(ret::<U256>(route_binary(&state, &input)), U256::new(1, 7));
    assert_eq!(ret::<U256>(route_primitive(&state, &input)), U256::new(0, 4294967303));
    assert_eq!(ret::<U256>(route_word(&state, &CamData::default())), U256::new(1, 0));
    assert_eq!(ret::<U256>(route_large(&state, &CamData::default())), U256::new(0, 18446744073709551616));
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// A narrowing `as` (and an implicit narrowing at `return`) lowered to Rust
/// `as`, which wraps; LANGUAGE.md: narrowing panics out of range.
#[test]
fn native_narrowing_casts_panic_out_of_range() {
    let source = r#"entity Host{type Byte=u8 type UnsignedWord=u64 routes{
        view narrow(value:u64)->Byte=>[return(value as Byte)]
        view sign(value:u64)->i8=>[return(value as i8)]
        view unsigned(value:i64)->UnsignedWord=>[return(value as UnsignedWord)]
        view nested(value:u64)->Byte=>[let converted=if true {value as Byte} else {0 as Byte}; return(converted)]
        view implicit(value:u64)->u8=>[return(value)]
        view widen(value:u8)->u64=>[return(value as u64)]
    }stored:u64=0{}}"#;
    run_native(
        "narrowing-casts",
        source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    std::panic::set_hook(Box::new(|_| {{}}));
    let state = CamData::from_payload(&HostState {{ stored: 0 }}, true);
    assert_eq!(ret::<u8>(route_narrow(&state, &CamData::input(None, &(255u64,)))), 255);
    assert_eq!(ret::<i8>(route_sign(&state, &CamData::input(None, &(127u64,)))), 127);
    assert_eq!(ret::<u64>(route_unsigned(&state, &CamData::input(None, &(17i64,)))), 17);
    assert_eq!(ret::<u8>(route_nested(&state, &CamData::input(None, &(255u64,)))), 255);
    assert_eq!(ret::<u64>(route_widen(&state, &CamData::input(None, &(255u8,)))), 255);
    rejected(std::panic::catch_unwind(|| route_narrow(&state, &CamData::input(None, &(256u64,)))));
    rejected(std::panic::catch_unwind(|| route_sign(&state, &CamData::input(None, &(128u64,)))));
    rejected(std::panic::catch_unwind(|| route_unsigned(&state, &CamData::input(None, &(-1i64,)))));
    rejected(std::panic::catch_unwind(|| route_nested(&state, &CamData::input(None, &(256u64,)))));
    rejected(std::panic::catch_unwind(|| route_implicit(&state, &CamData::input(None, &(256u64,)))));
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// `call` and `emit` payloads were serialized at the argument's width; the
/// callee (and an event reader) decodes the declared parameter types.
#[test]
fn native_call_and_event_payloads_carry_declared_types() {
    let source = r#"
type Size=u8
event Global(value:Size);
entity Host{
    type Wide=u64
    event Local(value:Wide,flag:bool,stamp:u16);
    routes{
        narrow(value:u64)=>[call consumeByte(value)]
        wide(value:u16)=>[call consumeWide(value)]
        local(value:u16)=>[let captured=value; call consumeWide(captured)]
        literal()=>[call consumeWide(9)]
        pair(value:u16,enabled:bool)=>[call consumePair(enabled,value)]
        ranged(start:u8,end:u8)=>[for item in start..end=>[call consumeWide(item)]]
        publish(x:u8)=>[let next=x+1; emit Local(next,true,9); emit Global(x);]
        consumeByte(value:u8)=>[]
        consumeWide(value:u64)=>[]
        consumePair(enabled:bool,value:u64)=>[]
    }
    last:u64=0{in consumeWide(value)=>value in consumePair(_,value)=>value}
    byte:u8=0{in consumeByte(value)=>value}
    flag:bool=false{in consumePair(enabled,_)=>enabled}
}"#;
    run_native(
        "declared-payloads",
        source,
        r#"
fn observe(out: Result<RouteOutput>) -> HostState { out.unwrap().state.deserialize_payload().unwrap() }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let state = CamData::from_payload(&HostState { last: 0, byte: 0, flag: false }, true);
    let overflow = std::panic::catch_unwind(|| route_narrow(&state, &CamData::input(None, &(256u64,))));
    assert!(overflow.is_err() || overflow.as_ref().is_ok_and(|r| r.is_err()), "u64 256 into a u8 formal must reject");
    assert_eq!(observe(route_narrow(&state, &CamData::input(None, &(255u64,)))).byte, 255);
    assert_eq!(observe(route_wide(&state, &CamData::input(None, &(300u16,)))).last, 300);
    assert_eq!(observe(route_local(&state, &CamData::input(None, &(700u16,)))).last, 700);
    assert_eq!(observe(route_literal(&state, &CamData::default())).last, 9);
    let pair = observe(route_pair(&state, &CamData::input(None, &(513u16, true))));
    assert_eq!(pair.last, 513);
    assert!(pair.flag);
    assert_eq!(observe(route_ranged(&state, &CamData::input(None, &(254u8, 255u8)))).last, 254);
    let published = route_publish(&state, &CamData::input(None, &(6u8,))).unwrap();
    assert_eq!(published.messages[0].data, bincode::serialize(&(7u64, true, 9u16)).unwrap());
    assert_eq!(published.messages[1].data, bincode::serialize(&(6u8,)).unwrap());
    println!("NATIVE_ORACLE_OK");
}"#,
    );
}

/// Macro arguments were passed at the argument's width (`u8` into a `u128`
/// parameter: E0308).
#[test]
fn native_macro_arguments_take_declared_types() {
    let source = r#"entity Host {
    macro choose(a:u128,b:u64) -> u128 = { a * 100000 + (b as u128) }
    macro nested(a:u128,b:u64) -> u128 = { @choose(a,b) }
    routes {
        view choose(a:u8,b:u64) -> u128 => [return(@nested(a,b))]
        view direct(a:u8) -> u128 => [return(@choose(a,7))]
    }
    value:u64=7{}
}"#;
    run_native(
        "macro-arguments",
        source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    let state = CamData::from_payload(&HostState {{ value: 7 }}, true);
    for (a, b) in [(9u8, 1000u64), (255u8, u64::MAX)] {{
        assert_eq!(ret::<u128>(route_choose(&state, &CamData::input(None, &(a, b)))), a as u128 * 100000 + b as u128);
    }}
    assert_eq!(ret::<u128>(route_direct(&state, &CamData::input(None, &(3u8,)))), 300007);
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// A phase body was a Rust block, so a phase `let` was out of scope in a
/// later phase's `where` (E0425); a comparison operand of `&&` in a guard was
/// widened as a number (`(a > 1) as u64 && ..`, E0308); `bytes` / `pubkey`
/// had no Rust type; `sys::pubkey` / `sys::balance` had no `CamData`
/// accessor; `sha256` of a `String` passed `&String` and returned
/// `[u8; 32]` for a `Vec<u8>`.
#[test]
fn native_phase_lets_bytes_and_system_fields() {
    let source = r#"entity Host {routes {
 top(x:u16)->u64 where ((x as u8)>1 && sys::now>0):throw 7=>[return(23)]
 phased(x:u16)->u64=>[
  first:[let boundary=x as u8;]
  second where boundary>1:throw 8:[return(31)]
 ]
 carry()->u64=>[first:[let value=9;] second where(value==9):throw 1:[return(value)]]
 digest(data:String)->Vec<u8> =>[let hash=std::crypto::sha256(data); return(hash)]
 digestBytes(data:bytes)->Vec<u8> =>[let hash=std::crypto::sha256(data); return(hash)]
 echoBytes(data:bytes)->bytes=>[return(data)]
 key()->pubkey=>[return(sys::pubkey)]
 funds()->u128=>[return(sys::balance)]
}}"#;
    run_native(
        "phases-bytes-sys",
        source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    std::panic::set_hook(Box::new(|_| {{}}));
    let state = CamData::from_payload(&HostState {{}}, true);
    let mut clocked = serde_json::to_value(CamData::input(None, &(3u16,))).unwrap();
    clocked[\"sys_now\"] = serde_json::json!(1u64);
    let clocked: CamData = serde_json::from_value(clocked).unwrap();
    assert_eq!(ret::<u64>(route_top(&state, &clocked)), 23);
    assert!(route_top(&state, &CamData::input(None, &(3u16,))).is_err());
    assert_eq!(ret::<u64>(route_phased(&state, &CamData::input(None, &(3u16,)))), 31);
    assert!(route_phased(&state, &CamData::input(None, &(1u16,))).is_err());
    rejected(std::panic::catch_unwind(|| route_phased(&state, &CamData::input(None, &(256u16,)))));
    assert_eq!(ret::<u64>(route_carry(&state, &CamData::default())), 9);
    let text: Vec<u8> = ret(route_digest(&state, &CamData::input(None, &(\"abc\".to_owned(),))));
    assert_eq!(text[..4], [0xba, 0x78, 0x16, 0xbf]);
    let raw: Vec<u8> = ret(route_digestBytes(&state, &CamData::input(None, &(vec![0x61u8, 0x62, 0x63],))));
    assert_eq!(raw, text);
    assert_eq!(ret::<Vec<u8>>(route_echoBytes(&state, &CamData::input(None, &(vec![1u8, 2],)))), vec![1, 2]);
    let mut json = serde_json::to_value(CamData::default()).unwrap();
    json[\"sys_pubkey\"] = serde_json::to_value(U256::new(0, 5)).unwrap();
    json[\"sys_balance\"] = serde_json::json!(77u128);
    let input: CamData = serde_json::from_value(json).unwrap();
    assert_eq!(ret::<U256>(route_key(&state, &input)), U256::new(0, 5));
    assert_eq!(ret::<u128>(route_funds(&state, &input)), 77);
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// A `pure fn` declared `-> u64` returning `.len()` returned a Rust `usize`
/// (E0308).
#[test]
fn native_pure_fn_length_results_take_the_declared_width() {
    let source = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/rust_empty_map_values.cam"),
    )
    .unwrap();
    run_native(
        "pure-fn-length",
        &source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    let state = CamData::from_payload(&ProbeState {{}}, true);
    for (values, count) in [(vec![], 0u64), (vec![7u64], 1), (vec![7, 7], 1), (vec![7, 9, 7, 10], 3)] {{
        assert_eq!(ret::<u64>(route_unique(&state, &CamData::input(None, &(values.clone(),)))), count);
        assert_eq!(ret::<u64>(route_distinct(&state, &CamData::input(None, &(values,)))), count);
    }}
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// A `let` / loop / expression binding that reuses a member name read the
/// member (EVM renames the local: the binding wins lexically); a parameter
/// that shadows a member took the member's width in arithmetic; an operation
/// with one literal operand was typed as the common type with `u64`.
#[test]
fn native_bindings_shadow_members_lexically() {
    let source = r#"entity Host{routes{
        view direct()->u64=>[let value=9; return(value)]
        view typed()->u64=>[let value=257 as u64; return(value+1)]
        view before()->u64=>[let value=value+1; return(value)]
        view parameter(value:u64,other:u16)->u64=>[return(value+other)]
        view branch(flag:bool)->u64=>[if flag=>[let value=11; return(value)] return(value)]
        view phased()->u64=>[first:[let value=9;] second where(value==9):throw 1:[return(value)]]
        view inner()->u64=>[let answer={let value=9; value}; return(answer)]
        view iterated(values:Vec<u64>)->Vec<u64> =>[let result={for value in values.iter(){value+1}}; return(result)]
        view looped(values:Vec<u64>)->u64=>[for value in values.iter()=>[call sink(value)] return(value)]
        sink(x:u64)=>[]
    }value:u8=1{}}"#;
    run_native(
        "member-shadowing",
        source,
        &format!(
            "{PANICS_IN_CAMCAST}
fn main() {{
    let state = CamData::from_payload(&HostState {{ value: 1 }}, true);
    let input = CamData::default();
    assert_eq!(ret::<u64>(route_direct(&state, &input)), 9);
    assert_eq!(ret::<u64>(route_typed(&state, &input)), 258);
    assert_eq!(ret::<u64>(route_before(&state, &input)), 2);
    assert_eq!(ret::<u64>(route_parameter(&state, &CamData::input(None, &(70000u64, 1u16)))), 70001);
    assert_eq!(ret::<u64>(route_branch(&state, &CamData::input(None, &(true,)))), 11);
    assert_eq!(ret::<u64>(route_branch(&state, &CamData::input(None, &(false,)))), 1);
    assert_eq!(ret::<u64>(route_phased(&state, &input)), 9);
    assert_eq!(ret::<u64>(route_inner(&state, &input)), 9);
    assert_eq!(ret::<Vec<u64>>(route_iterated(&state, &CamData::input(None, &(vec![10u64, 20],)))), vec![11, 21]);
    assert_eq!(ret::<u64>(route_looped(&state, &CamData::input(None, &(vec![300u64],)))), 1);
    println!(\"NATIVE_ORACLE_OK\");
}}"
        ),
    );
}

/// A user record named `CamCast` shadowed the runtime trait the generated
/// conversions call (E0107 / E0599); the container spells the trait in full.
#[test]
fn native_conversions_survive_a_user_type_named_camcast() {
    let source = r#"entity Host{type Word=U256 record CamCast{value:u64} routes{
        view narrow(x:u64)->u8=>[return(x)]
        view echo(x:u8)->Word=>[return(x)]
        view record_pair(x:CamCast,n:u8)->(CamCast,Word)=>[return(x,n)]
    }value:u64=7{}}"#;
    run_native(
        "camcast-record",
        source,
        r#"
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let state = CamData::from_payload(&HostState { value: 7 }, true);
    let (v,): (u8,) = bincode::deserialize(&route_narrow(&state, &CamData::input(None, &(200u64,))).unwrap().return_value.unwrap()).unwrap();
    assert_eq!(v, 200);
    assert!(std::panic::catch_unwind(|| route_narrow(&state, &CamData::input(None, &(256u64,)))).is_err());
    let (v,): (U256,) = bincode::deserialize(&route_echo(&state, &CamData::input(None, &(5u8,))).unwrap().return_value.unwrap()).unwrap();
    assert_eq!(v, U256::new(0, 5));
    let (r, w): (CamCast, U256) = bincode::deserialize(&route_record_pair(&state, &CamData::input(None, &(CamCast { value: 3 }, 9u8))).unwrap().return_value.unwrap()).unwrap();
    assert_eq!((r.value, w), (3, U256::new(0, 9)));
    println!("NATIVE_ORACLE_OK");
}"#,
    );
}

/// A `stateInit` option was silently dropped (`Default::default()` for
/// `Entity.state(..)`, a plain message for `~> to with {stateInit: ..}`); a
/// library constant calling a function (here building a memory map) was
/// emitted as a Rust `const` that does not compile. Both are X01 now.
#[test]
fn native_refuses_state_init_options_and_runtime_constants() {
    let target = "entity Target{routes{constructor()=>[]}}";
    for (i, action) in [
        "deploy Target with{stateInit:Target.state(code)}",
        "if false=>[deploy Target with{value:1,stateInit:Target.state(code)}]",
        "~>to with{stateInit:code}",
    ]
    .iter()
    .enumerate()
    {
        refused(
            &format!("state-init-{i}"),
            &format!("entity E{{routes{{go(code:CamData,to:address)=>[{action}]}}}} {target}"),
            "X01",
            "Container target does not implement TVM stateInit action options",
        );
    }
    refused(
        "map-constant",
        "library L{pure fn empty()->HashMap<u64,bool>{{}} const COUNT:u64=empty().len()} entity E{routes{idle()=>[]}}",
        "X01",
        "Native constant 'L.COUNT'",
    );
    // A record field named `stateInit` is not a send option.
    let (_, lib) = native_lib(
        "state-init-record",
        &format!("record R{{stateInit:u64}} entity E{{routes{{view go()->u64=>[let r=R{{stateInit:1}}; return(r.stateInit)]}}}} {target}"),
    );
    assert!(!lib.contains("compile_error!"), "{lib}");
}

/// The adapter itself is fail-loud for a `stateInit` it cannot carry.
#[test]
fn container_adapter_state_init_is_a_compile_error() {
    use cambrian_transpiler::codegen::{ContainerAdapter, SdkAdapter};
    assert!(ContainerAdapter.gen_build_state_init("Target", "code", &[], &[]).contains("compile_error!("));
    let opts = vec![("stateInit".to_string(), "code".to_string())];
    assert!(ContainerAdapter.gen_send_message("", &[], &[], "to", &opts, "    ", None).contains("compile_error!("));
    assert!(ContainerAdapter.gen_deploy_action("Target", "constructor", &opts, &[], &[], "    ").contains("compile_error!("));
}
