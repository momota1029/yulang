//! Read declarations and one closed enum case from standard input.
use std::{io, process::ExitCode};
use yu_core::effect::{
    Value,
    nominal::{Error, ResultStep, syntax},
};

fn main() -> ExitCode {
    let text = match io::read_to_string(io::stdin().lock()) {
        Ok(input) => input,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let checked = match syntax::compile(text.into()) {
        Ok(c) => c,
        Err(d) => {
            let message = match (&d.cause, d.constructor) {
                (syntax::Cause::Type(Error::Missing(_)), Some(name)) => {
                    format!("missing case for {name}")
                }
                (syntax::Cause::Type(Error::ExpectedFunction(_)), Some(name)) => {
                    format!("expected a function in {name}")
                }
                (syntax::Cause::Type(Error::ExpectedData(_)), Some(name)) => {
                    format!("expected data in {name}")
                }
                (cause, _) => format!("{cause:?}"),
            };
            eprintln!("error at bytes {:?}  {message}", d.range);
            return ExitCode::FAILURE;
        }
    };
    for range in checked.unreachable {
        eprintln!("warning at bytes {range:?}  unreachable arm");
    }
    // Every scalar expression in this syntax fragment is a literal
    // or a single read. Fuel is per VM entry.
    match checked.program.run(32) {
        ResultStep::Returned(Value::Int(n)) => println!("{n}"),
        ResultStep::Returned(Value::Bit(b)) => println!("{b}"),
        _ => {
            eprintln!("expected a closed scalar result");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
