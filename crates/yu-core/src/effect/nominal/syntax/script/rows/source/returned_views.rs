//! §4.2. Compare the published type of a declaration with the type
//! inferred for its explicitly typed lambda before adding a result view.
//! The examples use only primitive widening and a single operation family.
use super::*;
use std::fmt::Write;

fn arrow(text: &str, written: bool) -> String {
    let mut parts = text.split(" -> ");
    let mut ty = parts.next().unwrap();
    let mut stages = Vec::new();
    for next in parts {
        let (row, value) = if let Some(value) = next.strip_prefix("[out] ") {
            (if written { "some true" } else { "true" }, value)
        } else if let Some(value) = next.strip_prefix("[] ") {
            assert!(written);
            ("some false", value)
        } else {
            (if written { "none" } else { "false" }, next)
        };
        stages.push(format!("({ty:?}, {row})"));
        ty = value;
    }
    format!("⟨[{}], {ty:?}⟩", stages.join(", "))
}

#[test]
fn check_returned_views() {
    let prelude = Prelude::standard().unwrap();
    let inspect = |body: &str, ty: &str| {
        let src = format!("pub make (n:int){ty} = {body}\n1");
        match prelude.inspect_script(src.clone().into()) {
            Ok((_, types)) => {
                let ty = types
                    .iter()
                    .find(|(name, _)| name == "make")
                    .and_then(|(_, t)| t.as_deref())
                    .and_then(|t| t.strip_prefix("int -> "))
                    .unwrap_or_else(|| panic!("{src}: {types:?}"));
                Some(ty.to_owned())
            }
            Err(e) => {
                assert_eq!(e.cause, Cause::InconsistentTypes, "{src}: {e:?}");
                None
            }
        }
    };
    let mut report = String::from(
        r#"import Yulang.ReturnedViews
def flows (a b : String) : Bool := a == b || b == "any" || (a == "int" && b == "float")
def check := Yulang.ReturnedViews.Replay.check flows (fun (a b : Bool) => !a || b)
"#,
    );
    for (body, written, expected) in [
        (r"\(x:int) -> x", "int -> [out] int", Some("int -> int")),
        (r"\(x:float) -> x", "int -> float", Some("int -> float")),
        (r"\(x:int) -> x", "float -> int", None),
        (r"\(x:int) -> x", "int -> str", None),
        (
            r"\(x:int) (y:int) -> y",
            "int -> int -> float",
            Some("int -> int -> float"),
        ),
        (r"\(x:int) (y:int) -> y", "int -> str -> int", None),
        (r"\(x:int) (y:int) -> y", "int -> int -> str", None),
        (r"\(x:int) (y:int) -> y", "int -> int", None),
        (r"\(x:int) -> x", "int -> int -> int", None),
        (
            r"\(x:int) -> {say n; \(y:int) -> y}",
            "int -> [out] int -> [] int",
            Some("int -> [out] int -> int"),
        ),
        (
            r"\(x:int) -> {say n; \(y:int) -> y}",
            "int -> [] int -> [out] int",
            None,
        ),
        (
            r"\(x:int) (y:int) -> {say n; y}",
            "int -> int -> int",
            Some("int -> int -> [out] int"),
        ),
        (
            r"\(x:int) (y:int) -> {say n; y}",
            "int -> [out] int -> [] int",
            None,
        ),
        (
            r"\(x:int) (y:int) (z:int) -> z",
            "int -> int -> int -> any",
            Some("int -> int -> int -> any"),
        ),
    ] {
        let actual = inspect(body, "").unwrap();
        let observed = inspect(body, &format!(": {written}"));
        assert_eq!(observed.as_deref(), expected, "{body}: {written}");
        let observation = observed.map_or_else(
            || "none".to_owned(),
            |t| format!("(some {})", arrow(&t, false)),
        );
        writeln!(
            report,
            "example : check {} {} {observation} = true := by decide +kernel",
            arrow(&actual, false),
            arrow(written, true)
        )
        .unwrap();
    }
    for (source, view, wrong) in [
        ("int -> int", "int -> [out] int", "int -> [out] int"),
        (
            "int -> [out] int -> int",
            "int -> int -> int",
            "int -> int -> [out] int",
        ),
        (
            "int -> int -> int",
            "int -> int -> float",
            "int -> int -> int",
        ),
        ("int -> int", "float -> int", "float -> int"),
    ] {
        writeln!(
            report,
            "example : check {} {} (some {}) = false := by decide +kernel",
            arrow(source, false),
            arrow(view, true),
            arrow(wrong, false)
        )
        .unwrap();
    }
    if let Ok(path) = std::env::var("YULANG_RETURNED_VIEWS") {
        std::fs::write(path, report).unwrap();
    }
}
