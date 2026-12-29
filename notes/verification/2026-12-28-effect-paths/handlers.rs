//! Compare types, diagnostics, cells and observations of nested handlers.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let prefix = "act ask:\n    our get: () -> int\nact poll:\n    our get: () -> int\n";
    let mut count = 0;
    let mut accepted = 0;
    let mut run = |body: String| {
        let text = format!("{prefix}{body}\n");
        match lib.inspect_script(text.into()) {
            Ok((program, types)) => {
                let mut out = Vec::new();
                let result = program.run(&mut out, 256);
                println!(
                    "{count} ok {types:?} {} {result:?} {out:?}",
                    program.control_words()
                );
                accepted += 1;
            }
            Err(err) => println!("{count} error {err:?}"),
        }
        count += 1;
    };
    let values = [
        "3",
        "ask::get()",
        "poll::get()",
        "ask::get() + poll::get()",
        "poll::get() - ask::get()",
        "ask::get() + ask::get()",
        "if poll::get() == 0: ask::get() else: 2",
        "{my a = ask::get(); say a; a + 2}",
        r"(\x -> ask::get() + x) 5",
    ];
    for value in values {
        for inner in ["ask", "poll"] {
            for arm in [
                "k 4",
                "k 4 + k 5",
                "7",
                "ask::get() + k 6",
                "poll::get()",
                "(catch (k 2): ask::get(), j -> j 8)",
            ] {
                for ret in ["", "\n    x -> x + 100", "\n    x -> x + poll::get()"] {
                    let handler = format!(
                        "my inside = catch ({value}):\n    {inner}::get(), k -> {arm}{ret}"
                    );
                    // Cover the direct expression and an additional binding boundary.
                    run(format!("{handler}\ninside"));
                    let nested = format!("(catch ({value}): {inner}::get(), k -> {arm})");
                    if !ret.is_empty() {
                        continue;
                    }
                    for outer in ["ask", "poll"] {
                        run(format!("catch {nested}: {outer}::get(), j -> j 10"));
                        run(format!(
                            "catch (catch {nested}: {outer}::get(), j -> j 10): {inner}::get(), z -> z 2"
                        ));
                    }
                }
            }
        }
    }
    assert!(accepted != 0 && accepted < count);
    eprintln!(
        "{count} cases, {accepted} accepted, {} rejected",
        count - accepted
    );
}
