//! §2.4, §2.6. A prebound path and an explicit import share a
//! declaration slot. The path on its own opens no names.
use super::*;

#[test]
fn qualified_program_values_and_imports_resolve_the_same_export() {
    let call = "std::stats::series::rolling_mean 2 [1.0,3.0,5.0]";
    assert_eq!(run(call), ["[2.0, 4.0]"]);
    assert_eq!(
        run("my roll = std::stats::series::rolling_mean\nroll 2 [1.0,3.0,5.0]"),
        ["[2.0, 4.0]"]
    );
    let src = format!("use std::stats::series::*\n(rolling_mean 2 [1.0,3.0,5.0],{call})");
    assert_eq!(run(&src), ["([2.0, 4.0], [2.0, 4.0])"]);
    assert_eq!(
        run("use std::stats::mean as avg\n(avg [2.0,4.0],std::stats::mean [2.0,4.0])"),
        ["(3.0, 3.0)"]
    );
}

#[test]
fn a_path_does_not_open_a_glob_or_expose_a_private_binding() {
    let src = "my mean xs=71\n(mean [2.0],std::stats::mean [2.0,4.0])";
    assert_eq!(run(src), ["(71, 3.0)"]);
    for (src, name) in [
        ("my x=std::stats::mean [2.0]\nmean [1.0]", "mean"),
        ("std::stats::series::lag_size 1 [2.0]", "lag_size"),
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::Unknown(name.into())
        );
    }
    let src = r#"my f() = std::stats::mean ["bad"]
7"#;
    assert_eq!(compile(src).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn a_lexical_root_shadows_the_program_even_when_the_leaf_is_missing() {
    let src = "mod std:\n    pub mod stats:\n        pub mean a = a+2\nstd::stats::mean 3";
    assert_eq!(run(src), ["5"]);
    assert_eq!(
        compile(&src.replace("pub mean", "my mean"))
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("mean".into())
    );
    assert_eq!(
        run("mod m:\n    pub f xs=std::stats::mean xs\nm::f [2.0,4.0]"),
        ["3.0"]
    );
}
