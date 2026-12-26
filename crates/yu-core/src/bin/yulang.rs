//! Execute a checked Yulang source file with the standard prelude.
#[path = "../../native/allocator.rs"]
mod allocator;
#[cfg(all(test, feature = "cps-experiment"))]
#[path = "../../../../tools/continuations/cps/engine.rs"]
mod cps;
#[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
#[path = "../../../../tools/yumark_movie/cli.rs"]
mod movie;
#[cfg(feature = "pdf")]
#[path = "../../examples/math_pdf/cli.rs"]
mod pdf;
#[cfg(not(target_family = "wasm"))]
#[path = "yulang/realm.rs"]
mod realm;
#[cfg(not(target_family = "wasm"))]
#[path = "yulang/repl.rs"]
mod repl;
#[cfg(not(target_family = "wasm"))]
#[path = "yulang/wav/mod.rs"]
mod wav;
#[cfg(all(feature = "window", not(target_family = "wasm")))]
mod window;
use std::{
    env, fs,
    io::{self, IsTerminal},
    path::Path,
    process::ExitCode,
};
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, RunError, RunInput, RunTarget, ScriptError, Warning},
};

fn type_origins(
    origins: &yu_core::effect::nominal::syntax::TypeOrigins,
    entry: &Path,
    text: &str,
    at: &str,
) -> String {
    use std::fmt::Write;
    let mut result = format!(
        "type mismatch: {} is not {}\n",
        origins.actual.ty, origins.expected.ty
    );
    let related = [("expected", &origins.expected), ("actual", &origins.actual)];
    for (role, site) in related
        .into_iter()
        .chain(origins.callee.iter().map(|s| ("callee", s)))
    {
        let path = site.source.as_deref().unwrap_or(entry);
        let kind = site.kind.as_str().replace('-', " ");
        if role == "callee" {
            writeln!(
                result,
                "note: this callee requires an argument compatible with `{}`",
                site.ty
            )
            .unwrap();
        } else {
            writeln!(
                result,
                "note: {role} type comes from this {kind}: {}",
                site.ty
            )
            .unwrap();
        }
        writeln!(result, "    {}:{:?}", path.display(), site.range).unwrap();
        if let Some(excerpt) = site.excerpt(text) {
            writeln!(result, "{excerpt}").unwrap();
        }
    }
    result.push_str(at);
    result
}

fn method_error(
    e: &yu_core::effect::nominal::syntax::Diagnostic,
    text: &str,
    at: &str,
) -> Option<String> {
    use std::fmt::Write;

    let location = || match e.excerpt(text) {
        Some(line) if e.source.is_some() => format!("{at}\n{line}"),
        Some(line) => line,
        None => at.to_owned(),
    };
    match &e.cause {
        Cause::UnresolvedMethod(_) | Cause::MissingImpl { .. } => {
            let message = "no role implementation satisfies this method call";
            let mut out = format!(
                "compile error [yulang.unresolved-method]: {message}\n{}",
                location()
            );
            if let Cause::MissingImpl { receiver, .. } = &e.cause {
                write!(out, "\n  detail: {message} for receiver {receiver}").unwrap();
            }
            out.push_str("\nhint: add or import an impl for the receiver type, or call a method supported by that value");
            Some(out)
        }
        Cause::AmbiguousImpl { candidates, .. } => {
            let mut out = format!(
                "compile error [yulang.ambiguous-method]: more than one role implementation satisfies this method call\n{}",
                location()
            );
            for (name, span) in candidates {
                write!(out, "\nnote: matching impl method candidate: {name}").unwrap();
                if let Some(line) = e.excerpt_at(text, span.clone()) {
                    write!(out, "\n{line}").unwrap();
                }
            }
            out.push_str("\nhint: make the receiver type more specific or keep only one matching impl in scope");
            Some(out)
        }
        _ => None,
    }
}

// §7.4. Preserve short types verbatim. In a long signature, elide
// inner arguments first so the rest of the arrow and row stay visible.
fn abbreviate(ty: &str) -> Option<String> {
    const LIMIT: usize = 600;
    ty.chars().nth(LIMIT)?;
    let mut short = String::new();
    for keep in (1..=4).rev() {
        short.clear();
        let mut depth = 0usize;
        let mut skipped = false;
        for ch in ty.chars() {
            if matches!(ch, ')' | '}' | ']') {
                depth = depth.saturating_sub(1);
            }
            if depth < keep {
                short.push(ch);
                skipped = false;
            } else if !skipped {
                short.push_str("...");
                skipped = true;
            }
            if matches!(ch, '(' | '{' | '[') {
                depth += 1;
            }
        }
        if short.chars().nth(LIMIT).is_none() {
            return Some(short);
        }
    }
    // A long sequence of arrows or constraints can exceed the
    // budget even after eliding all the delimited parts.
    let end = short.char_indices().nth(LIMIT - 3)?.0;
    Some(format!("{}...", short[..end].trim_end()))
}

const USAGE: &str = "usage: yulang [run] [--lock] [-o PATH] [--print-roots] [--depth N] [--host native|unsupported|mock-server] [FILE | - | -e SOURCE | --eval SOURCE] [-- ARG...] | yulang check [--types | --types-full] FILE | yulang test FILE | yulang lock [--update] FILE | yulang fetch FILE | yulang realm install PATH [--version VERSION] | yulang realm pack PATH --out DIR | yulang movie [OPTIONS] FILE | yulang wav FILE [-o PATH]";

// Keep the application host and its argument parser out of the compiler.
// In particular, never search a project's working directory for a helper.
#[cfg(not(target_family = "wasm"))]
fn publish(args: impl Iterator<Item = std::ffi::OsString>) -> Result<ExitCode, String> {
    let host = env::current_exe()
        .map_err(|e| e.to_string())?
        .with_file_name(format!("yumark-app{}", env::consts::EXE_SUFFIX));
    let status = std::process::Command::new(&host)
        .args(args)
        .status()
        .map_err(|e| format!("{}: {e}. Install the complete Yulang package or build yumark-app alongside yulang.", host.display()))?;
    Ok(status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .map_or(ExitCode::FAILURE, ExitCode::from))
}

fn run() -> Result<ExitCode, String> {
    let mut args = env::args_os().skip(1).peekable();
    #[cfg(not(target_family = "wasm"))]
    let count = args.len();
    #[cfg(not(target_family = "wasm"))]
    match args.peek().and_then(|s| s.to_str()) {
        Some("web" | "paper") => return publish(args),
        None if count == 0 && io::stdin().is_terminal() && io::stdout().is_terminal() => {
            return repl::command(&[]);
        }
        Some("--help" | "-h") if count == 1 => {
            use std::io::Write;
            if let Err(error) = writeln!(
                io::stdout().lock(),
                "{USAGE}\n       yulang play FILE [--watch]  Play a score or loop it while editing\n       yulang repl [--depth N]  Start an interactive session\n       yulang web --help     Publish an interactive app\n       yulang paper --help   Typeset a Yumark article as HTML"
            ) && error.kind() != io::ErrorKind::BrokenPipe
            {
                return Err(format!("stdout: {error}"));
            }
            return Ok(ExitCode::SUCCESS);
        }
        _ => (),
    }
    let mut args = args
        .map(|arg| {
            arg.into_string()
                .map_err(|_| "arguments must be UTF-8".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?
        .into_iter();
    if let Some(command) = args.as_slice().first()
        && command == "movie"
    {
        #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
        return movie::run(&args.as_slice()[1..]);
        #[cfg(not(all(feature = "pdf", not(target_arch = "wasm32"))))]
        return Err("yulang movie requires the native CLI with --features syntax,pdf".into());
    }
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    if args
        .as_slice()
        .first()
        .is_some_and(|arg| arg == "check-map")
    {
        let [_, tex, yu] = args.as_slice() else {
            return Err("usage: yulang check-map SOURCE.tex DRAFT.yu".into());
        };
        // Both filenames come from the caller, never from the sidecar.
        let read = |path: &str| fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
        let file = format!("{yu}.map.json");
        let map = serde_json::from_str(&read(&file)?).map_err(|e| format!("{file}: {e}"))?;
        let count = yu_core::yumark::tex_map::verify(&map, &read(tex)?, &read(yu)?)?;
        println!("{count} items, source and draft match, review pending");
        return Ok(ExitCode::SUCCESS);
    }
    #[cfg(not(target_family = "wasm"))]
    if args.as_slice().first().is_some_and(|s| s == "realm") {
        return realm::command(args.as_slice());
    }
    #[cfg(not(target_family = "wasm"))]
    if args.as_slice().first().is_some_and(|s| s == "repl") {
        return repl::command(&args.as_slice()[1..]);
    }
    if args.as_slice().first().is_some_and(|s| s == "play") {
        args.next();
        #[cfg(all(feature = "playback", not(target_family = "wasm")))]
        return wav::play::run(args);
        #[cfg(not(all(feature = "playback", not(target_family = "wasm"))))]
        return Err("yulang play needs the native CLI with --features playback".into());
    }
    invoke(
        args,
        #[cfg(all(feature = "playback", not(target_family = "wasm")))]
        None,
    )
}

fn invoke(
    mut args: std::vec::IntoIter<String>,
    #[cfg(all(feature = "playback", not(target_family = "wasm")))] take: Option<
        wav::play::Take<'_>,
    >,
) -> Result<ExitCode, String> {
    let mut start_lock = false;
    let mut update = false;
    let mut experimental_cps = false;
    let mut script_args = Vec::new();
    let mode = match args.as_slice().first().map(String::as_str) {
        #[cfg(all(feature = "playback", not(target_family = "wasm")))]
        _ if take.is_some() => Some("play".to_owned()),
        Some("check" | "test" | "run" | "lock" | "fetch") => args.next(),
        #[cfg(not(target_family = "wasm"))]
        Some("wav") => args.next(),
        _ => Some("run".to_owned()),
    };
    let mut output = None;
    let usage = USAGE;
    let mut types = false;
    let mut full = false;
    let mut print = false;
    let mut depth = None;
    let mut host = None;
    let mut path = None;
    let mut inline = None;
    match mode.as_deref() {
        #[cfg(all(feature = "playback", not(target_family = "wasm")))]
        Some("play") => {
            let name = take.as_ref().ok_or(usage)?.name;
            path = Some(name.to_owned());
            output = Some(Path::new(name).with_extension("wav").display().to_string());
            script_args.extend(args);
        }
        #[cfg(not(target_family = "wasm"))]
        Some("wav") => {
            if matches!(args.as_slice(), [flag] if flag == "--help" || flag == "-h") {
                println!("{}", wav::HELP);
                return Ok(ExitCode::SUCCESS);
            }
            let (file, destination) = wav::arguments(&mut args)?;
            path = Some(file);
            output = Some(destination);
            script_args.extend(args);
        }
        Some("run") => {
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--" => {
                        script_args.extend(args);
                        break;
                    }
                    "--lock" if !start_lock => start_lock = true,
                    "--experimental-cps" if !experimental_cps => experimental_cps = true,
                    "--print-roots" if !print => print = true,
                    "-o" if output.is_none() => {
                        output = Some(
                            args.next()
                                .filter(|s| !s.is_empty() && s != "--")
                                .ok_or(usage)?,
                        );
                    }
                    "-o" => return Err(usage.into()),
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
        Some("lock" | "fetch") if cfg!(not(target_family = "wasm")) => {
            if mode.as_deref() == Some("lock")
                && args.as_slice().first().is_some_and(|s| s == "--update")
            {
                args.next();
                update = true;
            }
            path = args.next();
            if path
                .as_deref()
                .is_none_or(|p| p == "-" || p.starts_with("--"))
                || args.next().is_some()
            {
                return Err(usage.into());
            }
        }
        Some("check" | "test") => {
            path = args.next();
            if mode.as_deref() == Some("check")
                && matches!(path.as_deref(), Some("--types" | "--types-full"))
            {
                full = path.as_deref() == Some("--types-full");
                types = true;
                path = args.next();
            }
            if args.next().is_some() {
                return Err(usage.into());
            }
        }
        _ => return Err(usage.into()),
    }
    if start_lock
        && (cfg!(target_family = "wasm")
            || inline.is_some()
            || path.as_deref().is_none_or(|p| p == "-"))
    {
        return Err("--lock requires a source file".into());
    }
    if experimental_cps {
        if !cfg!(feature = "cps-experiment") {
            return Err(
                "--experimental-cps requires a yulang build with --features cps-experiment".into(),
            );
        }
        if host.is_some() || output.is_some() || print || !script_args.is_empty() {
            return Err(
                "usage: yulang run --experimental-cps [--depth N] [FILE | - | -e SOURCE | --eval SOURCE]"
                    .into(),
            );
        }
    }
    let host = host.unwrap_or_default();
    if output.is_some() && (host != Host::Native || path.as_deref().is_none_or(|s| s == "-")) {
        return Err("-o requires a source file and the native host".into());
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
            let read = || fs::read_to_string(file).map_err(|e| format!("{name}: {e}"));
            #[cfg(all(feature = "playback", not(target_family = "wasm")))]
            let read = || take.as_ref().map_or_else(read, |t| Ok(t.source.to_owned()));
            (read()?, file, Some(file))
        }
        _ => return Err(usage.into()),
    };
    let prelude_error = |e| format!("prelude: {e:?}");
    let prelude = || Prelude::standard().map_err(prelude_error);
    let text: std::sync::Arc<str> = text.into();
    let diagnostic = |e: yu_core::effect::nominal::syntax::Diagnostic| {
        let entry = source;
        let source = e.source.as_deref().unwrap_or(source);
        let at = format!("{}:{:?}: {}", source.display(), e.range, e.summary());
        if let Some(hint) = e.unsupported_hint() {
            let excerpt = e
                .excerpt(&text)
                .map(|s| format!("\n{s}"))
                .unwrap_or_default();
            return format!("{at}{excerpt}\nhint: {hint}");
        }
        if let Cause::UnboundRoleRow(name) = &e.cause {
            return format!(
                "unbound result row {name} in role method\nhint: declare `type effects` in the role, use `[effects]` in the result and define `type effects` in each impl\n{at}"
            );
        }
        if mode.as_deref() == Some("run")
            && let Some(message) = method_error(&e, &text, &at)
        {
            return message;
        }
        let explain = |summary: String| match e.origins.as_deref() {
            None => summary,
            Some(origins) => type_origins(origins, entry, &text, &summary),
        };
        let Some(first) = e.shape.as_deref() else {
            return explain(at);
        };
        let details = std::iter::successors(Some(first), |d| d.related.as_deref())
            .map(|d| format!("detail: {d}"))
            .collect::<Vec<_>>();
        explain(if mode.as_deref() == Some("run") {
            format!(
                "compile error [yulang.lowering]: source has lowering errors\n  {}\n  hint: run `yulang check` to see source ranges before running",
                details.join("\n  ")
            )
        } else {
            format!("{}\n{at}", details.join("\n"))
        })
    };
    let mut warn = |warning: &Warning| {
        eprintln!(
            "warning: {}:{:?}: {}",
            source.display(),
            warning.range,
            warning.message
        );
    };
    #[cfg(not(target_family = "wasm"))]
    if matches!(mode.as_deref(), Some("lock" | "fetch")) {
        let file = file.ok_or(usage)?;
        let fetch = mode.as_deref() == Some("fetch");
        let prelude = prelude()?;
        let mut plan = realm::prepare(file, update, true)?;
        if fetch {
            // Restore the entire pinned graph first, including transitive
            // dependencies an upgrade might no longer need.
            if plan.is_tracked() {
                prelude
                    .check_for_lock(text.clone(), file, &mut plan)
                    .map_err(&diagnostic)?;
            }
            plan = realm::prepare(file, true, true)?;
        }
        let script = prelude
            .check_for_lock(text.clone(), file, &mut plan)
            .map_err(diagnostic)?;
        script.warnings().iter().for_each(&mut warn);
        if !fetch {
            plan.save(true).map_err(|e| e.to_string())?;
        }
        return Ok(ExitCode::SUCCESS);
    }
    if mode.as_deref() == Some("test") {
        let suite = prelude()?
            .compile_tests_at(text.clone(), file)
            .map_err(diagnostic)?;
        suite.warnings().iter().for_each(&mut warn);
        return Ok(test(suite));
    }
    if mode.as_deref() == Some("check") {
        if !types {
            prelude()?
                .compile_at(text.clone(), file, false)
                .map_err(diagnostic)?
                .warnings()
                .iter()
                .for_each(&mut warn);
            return Ok(ExitCode::SUCCESS);
        }
        let (script, report) = prelude()?
            .inspect_at(text.clone(), file)
            .map_err(diagnostic)?;
        script.warnings().iter().for_each(&mut warn);
        let mut abbreviated = false;
        for (name, ty) in report {
            let ty = ty.as_deref().unwrap_or("…");
            if !full && let Some(short) = abbreviate(ty) {
                abbreviated = true;
                println!("{name}: {short}");
            } else {
                println!("{name}: {ty}");
            }
        }
        if abbreviated {
            eprintln!("hint: use `yulang check --types-full` to expand `...`");
        }
        return Ok(ExitCode::SUCCESS);
    }
    #[cfg(not(target_family = "wasm"))]
    // Sharing the execution path with run does not authorize downloads.
    let mut plan = match file {
        Some(path) if mode.as_deref() == Some("run") => {
            Some(realm::prepare(path, false, start_lock)?)
        }
        Some(path) => realm::tracked_offline(path)?,
        None => None,
    };
    let depth = depth.unwrap_or(131_072);
    #[cfg(feature = "cps-experiment")]
    if experimental_cps {
        use std::io::Write;
        use yu_core::effect::nominal::syntax::script::cps::Error;

        let checked = prelude()?.compile_cps_with_lock(
            text.clone(),
            file,
            #[cfg(not(target_family = "wasm"))]
            plan.as_mut(),
        );
        let program = checked.map_err(|e| match e {
            Error::Script(d) => diagnostic(d),
            Error::OutsideSubset(d) => format!(
                "{}:{:?}: outside the experimental CPS subset ({:?})\nhint: run without --experimental-cps",
                source.display(), d.range, d.cause
            ),
        })?;
        // Publish only a complete sequence of outputs. Do not
        // interpret a failed evaluation as permission to re-run a script.
        let bytes = program
            .run(depth)
            .map_err(|e| format!("{}: {e}", source.display()))?;
        io::stdout()
            .lock()
            .write_all(&bytes)
            .map_err(|e| format!("stdout: {e}"))?;
        #[cfg(not(target_family = "wasm"))]
        realm::after_run(plan, start_lock)?;
        return Ok(ExitCode::SUCCESS);
    }
    let native_file = host == Host::Native && file.is_some();
    let registers = host == Host::Native && !print && output.is_none();
    let input = RunInput::standard_with_lock(
        &text,
        file,
        native_file,
        registers,
        #[cfg(not(target_family = "wasm"))]
        plan.as_mut(),
    )
    .map_err(prelude_error)?;
    #[cfg(not(target_family = "wasm"))]
    let mut recording = output
        .as_ref()
        .filter(|_| matches!(mode.as_deref(), Some("wav" | "play")))
        .map(|path| (path, Vec::new()));
    let result = input.warn(&mut warn)
        .execute(|target| {
            let mut out = io::stdout().lock();
            let (script, literals) = match target {
                RunTarget::Registers(program) => {
                    program.run_with_args(&mut out, depth, host, &script_args)?;
                    return Ok(Vec::new());
                }
                RunTarget::Script(script, literals) => (script, literals),
            };
            let resource = |name: &str| {
                let path = source.with_file_name(name);
                fs::read_to_string(&path).map(Into::into).map_err(|e| format!("resource {}: {e}", path.display()))
            };
            #[cfg(not(target_family = "wasm"))]
            if let Some((path, commands)) = &mut recording {
                let mut capture = wav::Capture { console: &mut out, commands };
                let job = yu_core::effect::nominal::syntax::script::PrintJob {
                    destination: path, options: Ok(&["--wav".into()]), documents: &mut Vec::new(),
                };
                return script.run_with_print_job(&mut capture, depth, &script_args, resource, job)
                    .map(|(roots, _)| roots);
            }
            let Some(strings) = literals else {
                return script.run_with_args(&mut out, depth, host, &script_args);
            };
            let destination = output.clone().unwrap_or_else(|| source.with_extension("pdf").display().to_string());
            #[cfg(feature = "pdf")]
            let renderer = pdf::Renderer::load(strings, &text);
            #[cfg(feature = "pdf")]
            let options = renderer.as_ref().map(|r| r.options.as_slice()).map_err(String::as_str);
            #[cfg(not(feature = "pdf"))]
            let options = {
                let _ = strings;
                Err("PDF support is unavailable in this build (build yulang with --features syntax,pdf)")
            };
            let mut documents = Vec::new();
            let (roots, boxes) = script.run_with_print_job(
                &mut out, depth, &script_args,
                resource,
                yu_core::effect::nominal::syntax::script::PrintJob { destination: &destination, options, documents: &mut documents },
            )?;
            #[cfg(feature = "pdf")]
            if !documents.is_empty() {
                pdf::publish(renderer, source, &text, script.render_sources(), boxes, documents, output.as_deref())
                    .map_err(|e| RunError::Abort(e.into()))?;
            }
            #[cfg(not(feature = "pdf"))]
            drop(boxes);
            Ok(roots)
        })
        .map_err(|e| match e {
            ScriptError::Runtime(e) => runtime_error(e),
            ScriptError::Compile(e) | ScriptError::AfterRun(e) => diagnostic(e),
            ScriptError::Both(run, check) => {
                format!("{}\n{}", runtime_error(run), diagnostic(check))
            }
        })?;
    #[cfg(not(target_family = "wasm"))]
    realm::after_run(plan, start_lock)?;
    #[cfg(not(target_family = "wasm"))]
    if let Some((path, commands)) = recording {
        #[cfg(all(feature = "playback", not(target_family = "wasm")))]
        if let Some(take) = take {
            *take.commands = commands;
            return Ok(ExitCode::SUCCESS);
        }
        wav::publish(Path::new(path), &commands).map_err(|e| format!("wav: {e}"))?;
    }
    if print {
        println!("run roots [{}]", result.join(", "));
    }
    Ok(ExitCode::SUCCESS)
}

fn runtime_error(e: RunError) -> String {
    match e {
        RunError::Abort(msg) => msg.to_string(),
        RunError::Io(e) => e.to_string(),
        RunError::Timeout => "call depth exceeded (adjust with --depth N)".into(),
        RunError::InvalidImage => "invalid code image".into(),
    }
}

fn test(suite: yu_core::effect::nominal::syntax::script::TestSuite) -> ExitCode {
    let mut passed = 0;
    let mut failed = 0;
    suite.run(65_536, |binding, outcome, out| {
        let Err(error) = outcome else {
            passed += 1;
            return;
        };
        failed += 1;
        eprintln!("FAIL {}", binding.name);
        match error {
            RunError::Abort(message) if &*message == "assertion failed" => {
                eprintln!("assertion failure [yulang.assertion-failed]: {message}")
            }
            RunError::Abort(message) if message.starts_with("assertion failed: ") => {
                eprintln!("assertion failure [yulang.assertion-equality-failed]: {message}")
            }
            error => eprintln!("runtime error: {}", runtime_error(error)),
        }
        eprintln!("{}", binding.excerpt());
        if !out.is_empty() {
            eprintln!("  captured stdout:");
            for line in String::from_utf8_lossy(out).lines() {
                eprintln!("    {line}");
            }
        }
    });
    println!("test result: {passed} passed; {failed} failed");
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(not(all(feature = "window", not(target_family = "wasm"))))]
fn execute() -> Result<ExitCode, String> {
    // Windows has a small process stack. On Unix an unoptimized build
    // can also exhaust it before the checker reaches its own bound on
    // nested method calls. This does not change the Yulang depth budget.
    #[cfg(any(windows, all(unix, debug_assertions)))]
    let result = std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(run)
        .map_err(|e| e.to_string())
        .and_then(|worker| {
            worker
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e))
        });
    #[cfg(not(any(windows, all(unix, debug_assertions))))]
    let result = run();
    result
}

fn main() -> ExitCode {
    #[cfg(all(feature = "window", not(target_family = "wasm")))]
    let result = window::run(run);
    #[cfg(not(all(feature = "window", not(target_family = "wasm"))))]
    let result = execute();
    match result {
        Ok(status) => status,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
