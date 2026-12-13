#![cfg(feature = "syntax")]

#[path = "../build/index.rs"]
mod index;

const LIB: &str = include_str!("../../../lib/std/prelude.yu");
const SOURCE: &str = include_str!("../../../lib/std/list.yu");

#[test]
fn constructor_names_and_order_come_from_the_module() {
    let changed = LIB.replace("nil | just 'a", "some 'a | none");
    let renamed = SOURCE
        .replace("opt::nil", "opt::none")
        .replace("opt::just", "opt::some");
    assert_eq!(
        index::compile(LIB, SOURCE),
        index::compile(&changed, &renamed)
    );
    assert!(index::compile(LIB, &renamed).is_err());
}

#[test]
fn each_arm_controls_its_own_result_and_interpolation_order() {
    let replaced = SOURCE
        .replace("just x -> x", "just x -> builtin::abort \"disabled\"")
        .replace(
            "index %{i} out of bounds for length %{builtin::length xs}",
            "length %{builtin::length xs}, rejected %{i} {literal}",
        );
    let plan = index::compile(LIB, &replaced).unwrap();
    assert!(!plan.contains("Exit::Return"));
    assert!(plan.contains("disabled"));
    assert!(plan.contains("length {}, rejected {} {{literal}}"));
    assert!(plan.contains("xs.len(), position"));
}

#[test]
fn malformed_or_incomplete_implementations_cannot_fall_back_to_an_old_lookup() {
    for invalid in [
        SOURCE.replace("just x -> x", "just x -> unknown"),
        SOURCE.replace("type value = 'a", "type value = int"),
        SOURCE.replace("list_get xs i", "list_get i xs"),
        SOURCE.replace("builtin::abort", "other::abort"),
        SOURCE.replace("%{i}", "%{unbound}"),
        SOURCE.replace("opt::nil", "opt::just y"),
        SOURCE.replace("opt::just x -> x", ""),
    ] {
        assert!(index::compile(LIB, &invalid).is_err(), "{invalid}");
    }
}
