//! Only the declared key chooses an implementation. Every occurrence
//! of repr in the argument is checked against that implementation.
use super::*;

const RENDER: &str = r#"struct backend { label:str }
struct command 'k 'v { value:list 'v, format:'k }
role Render 'backend 'key:
    type repr
    our backend.render: command 'key repr -> repr
impl backend: Render int:
    type repr = str
    our b.render req = b.label + (req.value.join "!")
impl Render backend bool:
    type repr = bool
    our b.render req = true
our run b req = b.render req
our relay b req = run b req
my b = backend {label:"Hi "}
"#;

fn reject(source: &str) {
    let lib = Prelude::standard().unwrap();
    assert!(lib.compile_script(source.into()).is_err(), "{source}");
    assert!(lib.inspect_script(source.into()).is_err(), "{source}");
}

#[test]
fn a_list_center_and_its_dictionary_survive_generalization() {
    let src = format!(
        r#"{RENDER}
run b (command {{format:1, value:["there","ok"]}})
relay b (command {{format:true, value:[]}})"#
    );
    let ty = "'a -> command('b, 'c) -> 'c where 'a: Render('b, repr = 'c)";
    check(&src, &[("run", ty), ("relay", ty)]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["\"Hi there!ok\"", "true"]
    );
    for arg in ["1", "[1]", "[backend {label:\"bad\"}]"] {
        reject(&format!(
            "{RENDER}relay b (command {{format:true, value:{arg}}})"
        ));
    }
}

#[test]
fn every_argument_around_the_key_uses_the_same_associated_type() {
    let defs = r#"struct backend { label:str }
struct command 'u 'k 'v { value:'v, format:'k, other:'u }
role Render 'backend 'key:
    type repr
    our backend.render: command repr 'key repr -> repr
impl Render backend bool:
    type repr = str
    our b.render req = b.label
our run b req = b.render req
my b = backend {label:"yes"}
"#;
    let src = format!("{defs}run b (command {{format:true, value:\"x\", other:\"y\"}})");
    check(
        &src,
        &[(
            "run",
            "'a -> command('b, 'c, 'b) -> 'b where 'a: Render('c, repr = 'b)",
        )],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["\"yes\""]
    );
    for bad in ["\"x\"", "\"y\""] {
        reject(&src.replace(bad, "false"));
    }
}

#[test]
fn a_fixed_list_is_not_widened_and_an_open_literal_is_converted_before_use() {
    let defs = RENDER
        .replace("type repr = bool", "type repr = float")
        .replace(
            "req = true",
            r#"req = if req.value.show == "[1.0]": 2.0 else: 3.0"#,
        );
    let call = "relay b (command {format:true, value:[1]})";
    let src = format!("{defs}{call}");
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2.0"]);
    reject(&format!(
        "{defs}my xs: list int = [1]\n{}",
        call.replace("[1]", "xs")
    ));
}
