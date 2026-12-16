//! Run the fixed-line kernel, e.g. `cargo run -p yu-core --example paginate -- 6 3 4 6`.
//! Without arguments, read one such problem per line for the Lean comparison.
use std::{env, io, num::NonZeroU32, process::ExitCode};
use yu_core::pagination::paginate;

fn show(mut words: impl Iterator<Item = impl AsRef<str>>) -> Result<(), String> {
    let number = |s: &str| {
        s.parse::<NonZeroU32>()
            .map_err(|_| format!("expected a positive line count, got {s:?}"))
    };
    let capacity = number(words.next().ok_or("expected a page capacity")?.as_ref())?;
    let paragraphs = words
        .map(|n| number(n.as_ref()))
        .collect::<Result<Vec<_>, _>>()?;
    // Keep the example's table bounded even for a mistyped line count.
    match paginate(capacity, &paragraphs, 1_000_000) {
        Ok(Some(layout)) => println!("pages={:?} cost={}", layout.lines, layout.squared_slack),
        Ok(None) => println!("no solution"),
        Err(limit) => return Err(format!("pagination resource limit ({limit:?})")),
    }
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1).peekable();
    let result = if args.peek().is_some() {
        show(args)
    } else {
        io::stdin().lines().try_for_each(|line| {
            let text = line.map_err(|e| e.to_string())?;
            show(text.split_whitespace())
        })
    };
    if let Err(e) = result {
        eprintln!("{e}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
