//! Execute a checked Yulang source file with the standard prelude.
use std::{
    env, fs,
    io::{self, IsTerminal},
    path::Path,
    process::ExitCode,
};
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, RunError},
};

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let mode = args.next();
    let usage = "usage: yulang run [--print-roots] [--depth N] [--host native|unsupported|mock-server] [FILE | - | -e SOURCE | --eval SOURCE] | yulang check [--types] FILE | yulang test FILE";
    let mut types = false;
    let mut print = false;
    let mut depth = None;
    let mut host = None;
    let mut path = None;
    let mut inline = None;
    match mode.as_deref() {
        Some("run") => {
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--print-roots" if !print => print = true,
                    flag if host.is_none() && (flag == "--host" || flag.starts_with("--host=")) => {
                        let value = flag
                            .strip_prefix("--host=")
                            .map(str::to_owned)
                            .or_else(|| args.next());
                        host = Some(match value.as_deref() {
                            Some("native") => Host::Native,
                            Some("mock-server") => Host::MockServer,
                            Some("unsupported") => Host::Unsupported,
                            _ => return Err(usage.into()),
                        });
                    }
                    "--depth" if depth.is_none() => {
                        depth = Some(
                            args.next()
                                .ok_or(usage)?
                                .parse::<usize>()
                                .map_err(|_| usage)?,
                        );
                    }
                    "-e" | "--eval" if inline.is_none() => inline = Some(args.next().ok_or(usage)?),
                    flag if flag.starts_with("--eval=") && inline.is_none() => {
                        let text = &flag["--eval=".len()..];
                        if text.is_empty() {
                            return Err(usage.into());
                        }
                        inline = Some(text.to_owned());
                    }
                    flag if flag.starts_with("--") || flag == "-e" => return Err(usage.into()),
                    _ if path.is_none() => path = Some(arg),
                    _ => return Err(usage.into()),
                }
            }
            if inline.is_none() && path.is_none() && !io::stdin().is_terminal() {
                path = Some("-".into());
            }
        }
        Some("check" | "test") => {
            path = args.next();
            if mode.as_deref() == Some("check") && path.as_deref() == Some("--types") {
                types = true;
                path = args.next();
            }
            if args.next().is_some() {
                return Err(usage.into());
            }
        }
        _ => return Err(usage.into()),
    }
    // Select exactly one input before opening a file or consuming a pipe.
    let (text, source, file) = match (path.as_deref(), inline) {
        (None, Some(text)) => (text, Path::new("<eval>.yu"), None),
        (Some("-"), None) => (
            io::read_to_string(io::stdin().lock()).map_err(|e| format!("stdin: {e}"))?,
            Path::new("<stdin>.yu"),
            None,
        ),
        (Some(name), None) => {
            let file = Path::new(name);
            (
                fs::read_to_string(file).map_err(|e| format!("{name}: {e}"))?,
                file,
                Some(file),
            )
        }
        _ => return Err(usage.into()),
    };
    let prelude = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
    let text: std::sync::Arc<str> = text.into();
    let (script, report) = if types {
        prelude.inspect_at(text.clone(), file)
    } else {
        prelude
            .compile_at(text.clone(), file, mode.as_deref() == Some("test"))
            .map(|s| (s, Vec::new()))
    }
    .map_err(|e| {
        let source = e.source.as_deref().unwrap_or(source);
        let at = format!("{}:{:?}: {:?}", source.display(), e.range, e.cause);
        if mode.as_deref() == Some("run") && matches!(e.cause, Cause::UnresolvedMethod(_)) {
            let location = e.excerpt(&text).unwrap_or(at);
            return format!("compile error [yulang.unresolved-method]: no role implementation satisfies this method call\n{location}\nhint: add or import an impl for the receiver type, or call a method supported by that value");
        }
        match e.shape {
            Some(detail) if mode.as_deref() == Some("run") => format!(
                "compile error [yulang.lowering]: source has lowering errors\n  detail: {detail}\n  hint: run `yulang check` to see source ranges before running"
            ),
            Some(detail) => format!("detail: {detail}\n{at}"),
            None => at,
        }
    })?;
    if mode.as_deref() == Some("check") {
        for (name, ty) in report {
            println!("{name}: {}", ty.as_deref().unwrap_or("…"));
        }
        return Ok(());
    }
    let result = script
        .run_with_host(
            &mut io::stdout().lock(),
            depth.unwrap_or(65_536),
            host.unwrap_or_default(),
        )
        .map_err(|e| match e {
            RunError::Abort(msg) => msg.to_string(),
            RunError::Io(e) => e.to_string(),
            RunError::Timeout => "call depth exceeded (adjust with --depth N)".into(),
            RunError::InvalidImage => "invalid code image".into(),
        })?;
    if print {
        println!("run roots [{}]", result.join(", "));
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
