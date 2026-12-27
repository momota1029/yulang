//! Compare inferred types, failures and runs for joins with different shapes.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    let arms = [
        "x",
        "2",
        "box::wrap x",
        "box::wrap (x, x)",
        "other::num 1",
        "(x,)",
        "(x, x)",
        "({n: x,})",
        "({n: x, m: true})",
        "[x]",
        "id",
    ];
    for a in arms {
        for b in arms {
            for use_site in [
                "y",
                "(y, x + x)",
                "y + x",
                "y == x",
                "id y",
                "if flag: y else: x",
                "({..y, m: 1})",
                "y.n",
            ] {
                let src = format!(
                    "enum box 'a = wrap 'a\nenum other = num int\nour id a = a\n\
                     our f flag x = {{my y = if flag: {a} else: {b}; {use_site}}}\n\
                     f true 2\nf false 2"
                );
                match lib.inspect_script(src.into()) {
                    Ok((script, types)) => {
                        let mut output = Vec::new();
                        let run = script.run(&mut output, 1024);
                        println!("ok {types:?} {run:?} {output:?}");
                        accepted += 1;
                    }
                    Err(error) => {
                        println!("err {:?} {:?}", error.cause, error.range);
                        rejected += 1;
                    }
                }
            }
        }
    }
    println!("{accepted} accepted, {rejected} rejected");
}
