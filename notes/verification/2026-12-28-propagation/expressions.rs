//! Observe signatures, diagnostics and runs for the same operator expressions.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    for body in [
        "x + x",
        "x.add x",
        "x * x",
        "x / x",
        "x.div x",
        "(x / x) / x",
        "(x / x) + (x / x)",
        "(x + x, x + x)",
        "x == x",
        "x < x",
        "x < 1",
        "if true: x else: x / 2",
    ] {
        for wrapper in [
            "our f x = BODY",
            "our f x = {my y = BODY; (y, y)}",
            "our f x = {my g a = BODY; g x}",
            "our f x = if true: BODY else: f x",
        ] {
            for arg in ["3", "2.5", "\"a\"", "true"] {
                let src = format!("{}\nf {arg}", wrapper.replace("BODY", body));
                match lib.inspect_script(src.into()) {
                    Ok((script, types)) => {
                        let mut stdout = Vec::new();
                        let result = script.run(&mut stdout, 1024);
                        println!("ok {types:?} {result:?} {stdout:?}");
                        accepted += 1;
                    }
                    Err(issue) => {
                        println!("{:?} {:?}", issue.cause, issue.range);
                        rejected += 1;
                    }
                }
            }
        }
    }
    println!("{accepted} accepted, {rejected} rejected");
}
