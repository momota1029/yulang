//! Ship the exporter with the native CLI. Only this subcommand starts Python.
use std::{
    env, fs,
    path::PathBuf,
    process::{Command, ExitCode},
};

pub(super) fn run(args: &[String]) -> Result<ExitCode, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    for (name, source) in [
        ("detect.py", include_str!("detect.py")),
        ("labels.py", include_str!("labels.py")),
        ("rhythm.py", include_str!("rhythm.py")),
        ("motion.py", include_str!("motion.py")),
        ("pop.py", include_str!("pop.py")),
        ("movie.py", include_str!("movie.py")),
        ("reverb.py", include_str!("reverb.py")),
        ("score.py", include_str!("score.py")),
        ("synth.py", include_str!("synth.py")),
        ("portraits.py", include_str!("portraits.py")),
        ("mascots.py", include_str!("mascots.py")),
        ("tempo.py", include_str!("tempo.py")),
        ("timeline.py", include_str!("timeline.py")),
        ("voices.py", include_str!("voices.py")),
        ("render.py", include_str!("render.py")),
        ("performer.py", include_str!("performer.py")),
    ] {
        fs::write(dir.path().join(name), source).map_err(|e| e.to_string())?;
    }
    let python = env::var_os("YUMARK_MOVIE_PYTHON")
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("YUMARK_MOVIE_HOME")
                .map(|root| PathBuf::from(root).join(".runtime/bin/python"))
        })
        .unwrap_or_else(|| "python3".into());
    let mut child = Command::new(&python);
    child
        .args(["-E", "-s", "-B"])
        .arg(dir.path().join("movie.py"))
        .arg(env::current_exe().map_err(|e| e.to_string())?)
        .args(args);
    if let Ok(path) = super::pdf::fonts::locate(super::pdf::fonts::BODY[1]) {
        child.env("YUMARK_CAPTION_FONT", path);
    }
    let status = child.status().map_err(|e| {
        format!(
            "yulang movie: {}: {e} (set YUMARK_MOVIE_PYTHON)",
            python.display()
        )
    })?;
    Ok(if status.success() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
