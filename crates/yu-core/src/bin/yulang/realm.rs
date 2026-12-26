//! Native subcommands and the publication boundary after successful execution.
use std::{path::Path, process::ExitCode};
use yu_core::effect::nominal::syntax::realm::{Lock, install, pack};

pub(super) fn command(args: &[String]) -> Result<ExitCode, String> {
    let usage =
        "usage: yulang realm install PATH [--version VERSION] | yulang realm pack PATH --out DIR";
    let [_, op, dir, rest @ ..] = args else {
        return Err(usage.into());
    };
    if dir.is_empty() || dir.starts_with("--") {
        return Err(usage.into());
    }
    if op == "pack" {
        let [flag, out] = rest else {
            return Err(usage.into());
        };
        if flag != "--out" || out.is_empty() || out.starts_with("--") {
            return Err(usage.into());
        }
        let path = pack(Path::new(dir), Path::new(out)).map_err(|e| e.to_string())?;
        println!("packed {}", path.display());
        return Ok(ExitCode::SUCCESS);
    }
    if op != "install" {
        return Err(usage.into());
    }
    let version = match rest {
        [] => None,
        [flag, v] if flag == "--version" => Some(v.as_str()),
        _ => return Err(usage.into()),
    };
    let path = install(Path::new(dir), version).map_err(|e| e.to_string())?;
    println!("installed {}", path.display());
    Ok(ExitCode::SUCCESS)
}

pub(super) fn prepare(file: &Path, update: bool, track: bool) -> Result<Lock, String> {
    Lock::for_cli(file, update, track).map_err(|e| e.to_string())
}

pub(super) fn tracked_offline(file: &Path) -> Result<Option<Lock>, String> {
    let plan = Lock::open(file, false).map_err(|e| e.to_string())?;
    Ok(plan.is_tracked().then_some(plan))
}

pub(super) fn after_run(plan: Option<Lock>, start: bool) -> Result<(), String> {
    if let Some(plan) = plan {
        let path = plan.path();
        plan.save(start).map_err(|e| {
            format!(
                "program completed successfully, but saving {} failed: {e}",
                path.display()
            )
        })?;
    }
    Ok(())
}
