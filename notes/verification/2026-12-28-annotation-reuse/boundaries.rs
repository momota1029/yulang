//! Differential checks for repeated formal parameters and product columns.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let (mut accepted, mut rejected) = (0, 0);
    let mut check = |src: String| match lib.inspect_script(src.into()) {
        Ok((script, types)) => {
            let mut out = Vec::new();
            let result = script.run(&mut out, 512).unwrap();
            println!("ok {types:?} {} {result:?} {out:?}", script.control_words());
            accepted += 1;
        }
        Err(e) => {
            println!("error {e:?}");
            rejected += 1;
        }
    };
    let def = "struct cell {value: int}\nstruct other {value: int}\ntype number = float";
    let values = ["1", "2.0", "true", r#""a""#, "(1, 2)", "c", "d"];
    for ty in [
        "int", "float", "rat", "str", "bool", "cell", "number", "any", "_", "'a",
    ] {
        for x in values {
            for y in values {
                check(format!(
                    "{def}\npub keep(x: {ty}) = x\nmy c = cell {{value: 1}}\nmy d = other {{value: 2}}\nmy sample () = (keep {x}, keep {y})\nsample ()"
                ));
            }
        }
    }
    let def = "struct reading {name: str, samples: list int}\nmy r = reading {name: \"a\", samples: [1, 2]}";
    let rows = [
        "[]",
        "[(true, r, 1, r)]",
        "[(true, r, (1, 2), r)]",
        "[(false, r, [3, 4], r)]",
        "[(true, r, 2, {name: \"b\", samples: []})]",
        "[(false, r, r, 3)]",
    ];
    for inner in ["_", "int", "(int, int)", "list int", "reading"] {
        for x in rows {
            for y in rows {
                check(format!(
                    "{def}\nmy keep(xs: list (bool, reading, {inner}, reading)) = xs\nmy sample () = (keep {x}, keep {y})\nsample ()"
                ));
            }
        }
    }
    let modules = r#"mod a:
    pub struct item {n: int}
    pub read(x: item) = x.n
mod b:
    pub struct item {s: str}
    pub read(x: item) = x.s
my x = a::item {n: 1}
my y = b::item {s: "b"}"#;
    for left in ["x", "y", "0", "true"] {
        for right in ["x", "y", "1", "false"] {
            check(format!(
                "{modules}\nmy sample () = (a::read x, b::read y, a::read {left}, b::read {right})\nsample ()"
            ));
        }
    }
    println!("{accepted} accepted, {rejected} rejected");
}
