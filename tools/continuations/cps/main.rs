//! Selective CPS for checked bytecode and a restricted source dialect.
//! The latter uses the standard Yulang front end and a separate Script oracle.
include!("engine.rs");

#[cfg(not(test))]
mod elision_bench;
#[cfg(not(test))]
mod fixtures;
#[cfg(not(test))]
mod measure;
#[cfg(not(test))]
mod standalone;

#[cfg(not(test))]
fn main() {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let result = match args.as_slice() {
        [mode] if mode == "bench" => return measure::run(),
        [mode] if mode == "source-bench" => standalone::bench(),
        [mode] if mode == "boundary-bench" => elision_bench::boundaries(),
        [mode] if mode == "direct-bench" => elision_bench::direct(),
        [mode] if mode == "known-bench" => elision_bench::known(),
        [mode] if mode == "effect-bench" => elision_bench::effectful(),
        [mode] if mode == "multi-bench" => elision_bench::multi(),
        [mode] if mode == "choice-bench" => elision_bench::choice(),
        [mode, file] if mode == "run" => standalone::run(file.as_ref()),
        _ => {
            Err("expected bench, source-bench, boundary-bench, direct-bench, known-bench, choice-bench, effect-bench, multi-bench or run FILE.yu".into())
        }
    };
    if let Err(message) = result {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
