//! Native subcommands and the publication boundary after successful execution.
use std::{path::Path, process::ExitCode};
use yu_core::effect::nominal::syntax::realm::{Lock, install};

pub(super) fn command(args: &[String]) -> Result<ExitCode, String> {
    let usage = "usage: yulang realm install PATH [--version VERSION]";
    let [_, op, dir, rest @ ..] = args else {
        return Err(usage.into());
    };
    if op != "install" || dir.is_empty() || dir.starts_with("--") {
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

pub(super) fn prepare(file: &Path, update: bool) -> Result<Lock, String> {
    Lock::open(file, update).map_err(|e| e.to_string())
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
