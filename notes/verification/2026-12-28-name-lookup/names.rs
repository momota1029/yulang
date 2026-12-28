//! Compare value, type, and diagnostic observations across two compilers.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let (mut accepted, mut rejected) = (0, 0);
    let mut check = |text: String| match lib.inspect_script(text.into()) {
        Ok((script, types)) => {
            let mut out = Vec::new();
            let result = script.run(&mut out, 256);
            println!("ok {types:?} {} {result:?} {out:?}", script.control_words());
            accepted += 1;
        }
        Err(e) => {
            println!("error {e:?}");
            rejected += 1;
        }
    };
    // Include ambiguities of ordinary values, constructors and aliases
    // to the same key. Exercise both declarations and uses in a child.
    for left in ["struct put {x:int}", "put x = x + 1", "put = 9"] {
        for right in ["struct put {y:bool}", "put x = x", "put = 7"] {
            let mods = format!(
                "mod a:\n    pub {left}\nmod b:\n    pub {right}\nmod c:\n    pub use a::put as via"
            );
            for imports in [
                "use a::*",
                "use c::via as put",
                "use a::*\nuse b::*",
                "use b::*\nuse a::put",
                "use a::{*,put}\nuse b::*",
                "use a::*\nuse c::via as put",
                "use b::put\nuse a::put",
                "use a::*\nmy put x = 11",
                "use a::*\nuse b::*\nmy put = 17",
                "use b::*",
            ] {
                for expr in [
                    "put",
                    "put 2",
                    "(put {x:3}).x",
                    "(put {y:true}).y",
                    "a::put 5",
                    "c::via 4",
                    "{my put = 8; put}",
                    "put false",
                ] {
                    check(format!("{mods}\n{imports}\nmy f () = {expr}\nf ()"));
                    let body = imports.replace('\n', "\n    ");
                    check(format!(
                        "{mods}\nmod d:\n    {body}\n    pub f () = {expr}\nd::f ()"
                    ));
                }
            }
        }
    }
    for src in [
        "use std::prelude::ref as put",
        "mod a:\n    pub use std::control::var::ref as via\nuse a::via as put",
        "mod a:\n    pub struct ref {x: int}\nuse a::ref as put",
        "mod a:\n    pub put = 32\nuse a::*\nuse std::control::var::ref as put",
    ] {
        for init in ["", "struct token {n:int}", "my put x = x"] {
            for expr in [
                "(put {run: \\f -> {f 7; ()}}).get()",
                "(put {x:8}).x",
                "put true",
                "put 3",
            ] {
                check(format!("{src}\n{init}\nmy f () = {expr}\nf ()"));
            }
        }
    }
    // A lazy body containing an ambiguous reference may remain unused.
    for setup in [
        "",
        "struct token {x:int}",
        "use std::prelude::ref as pointer",
    ] {
        for tail in ["42", "sample ()"] {
            check(format!(
                "{setup}\nmod one:\n    pub target x = x + 1\nmod two:\n    pub target x = x + 2\nuse one::*\nuse two::*\nmy sample () = target 0\n{tail}"
            ));
        }
    }
    // Effects, values and modules are allowed to share a spelling.
    let effects = "mod left:\n    pub act ask:\n        our get: () -> int\n    pub ask() = ask::get() + 1\nmod right:\n    pub act ask:\n        our other: () -> int\nmod bridge:\n    pub use left::ask as query\n";
    for imports in [
        "use left::ask",
        "use left::*",
        "use left::*\nuse right::*",
        "use left::*\nuse right::*\nuse left::ask",
        "use left::ask as query",
        "use bridge::*",
        "use bridge::query as ask",
        "use left::*\nmod ask:\n    pub value = 1",
        "use left::*\nact ask:\n    our local: () -> int",
        "use left::*\nmy ask() = 13",
    ] {
        for name in [
            "ask",
            "query",
            "left::ask",
            "bridge::query",
            "right::ask",
            "missing",
        ] {
            for expr in [
                format!("catch {name}::get():\n    {name}::get(), k -> k 3"),
                format!("catch left::ask():\n    {name}::get(), k -> k 3"),
                format!(
                    "my f(): [{name}] int = left::ask()\ncatch f():\n    left::ask::get(), k -> k 3"
                ),
                format!("catch {name}::other():\n    {name}::other(), k -> k 3"),
            ] {
                check(format!("{effects}{imports}\n{expr}"));
            }
        }
    }
    // Large name sets deliberately exceed the bit count.
    let mut src = String::from("mod many:\n");
    for i in 0..640 {
        src.push_str(&format!("    pub struct entry{i} {{n: int}}\n"));
    }
    src.push_str("use many::*\n");
    for i in [0, 9, 75, 255, 256, 511, 512, 639, 640] {
        check(format!("{src}(entry{i} {{n: 42}}).n"));
    }
    println!("{accepted} accepted, {rejected} rejected");
}
