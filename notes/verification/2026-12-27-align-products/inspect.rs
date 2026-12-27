//! Compare published types, evaluation, and the cause and range of errors.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let records = r#"pub make a b = if b: ({x:(if a: 1 else: "str"),}) else: ({})
pub again a b c = if c: make a b else: ({x:false,})
pub with_default r = {..r,x:2}
pub test a b c = (with_default (again a b c)).x"#;
    let cases = [
        format!(
            "{records}\ntest true true true\ntest false true true\ntest false false true\ntest true false false"
        ),
        format!("{records}\npub wrong a b = (make a b).x"),
        "pub choice b x = if b: just x else: 1\nchoice true 2\nchoice false 2".into(),
        "pub pair b x = if b: (x,1) else: (x,2,3)\npair true 42\npair false 42".into(),
        "pub f(p: int -> unit) = p\nf 2".into(),
        "pub f(p: int) = p\nf (1, 2)".into(),
        "pub f(p: int) = p\nf (:some 2)".into(),
        "pub f(p: int -> unit) = p\nf {z:2,x:1}".into(),
    ];
    for (i, case) in cases.into_iter().enumerate() {
        match lib.inspect_script(case.into()) {
            Ok((script, types)) => {
                let mut output = Vec::new();
                let values = script.run(&mut output, 1024).unwrap();
                println!("{i} {types:?} {values:?} {output:?}");
            }
            Err(error) => println!("{i} {:?} {:?}", error.cause, error.range),
        }
    }
}
