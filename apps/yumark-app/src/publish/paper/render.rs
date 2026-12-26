//! Render all choices from the original source. Files and runtime state
//! are private to one candidate. The companion can share checked code.
use super::frame::{Frame, Outlines};
use anyhow::{Context, Result, ensure};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use yu_core::typeset::html::inputs::{Controls, Publication};

pub(super) fn frames(
    source: &Path,
    root: &Path,
    choices: &[String],
) -> Result<(Vec<Frame>, Outlines, Controls)> {
    let (renderer, bundled) = renderer()?;
    let fonts = env::var_os("YUMARK_FONTS")
        .map(fs::canonicalize)
        .transpose()?;
    let command = || {
        let mut cmd = Command::new(&renderer);
        if let Some(path) = &fonts {
            cmd.env("YUMARK_FONTS", path);
        }
        cmd
    };
    let dir = |i: usize| root.join(i.to_string());
    let count = choices.len().max(1);
    for i in 0..count {
        let cwd = dir(i);
        fs::create_dir(&cwd)?;
        if let Some(choice) = choices.get(i) {
            // Labels are data. Never interpolate them into a manuscript.
            fs::write(cwd.join("yumark-choice.txt"), choice)?;
        }
    }

    let output = "article.html";
    let interactive = bundled && choices.is_empty();
    if bundled && count > 1 {
        let status = command()
            .current_dir(root)
            .arg("--html-series")
            .arg(count.to_string())
            .arg(source)
            .arg(output)
            .stdout(Stdio::null())
            .status()?;
        ensure!(status.success(), "math_pdf failed to render the choices");
    } else {
        let render = |i| -> Result<()> {
            let status = command()
                .current_dir(dir(i))
                .arg(if interactive {
                    "--html-paper"
                } else {
                    "--html"
                })
                .arg(source)
                .arg(output)
                .status()?;
            ensure!(status.success(), "math_pdf failed for choice {i}");
            Ok(())
        };
        for i in (0..count).step_by(2) {
            std::thread::scope(|s| -> Result<()> {
                let other = (i + 1 < count).then(|| s.spawn(|| render(i + 1)));
                render(i)?;
                if let Some(job) = other {
                    job.join()
                        .map_err(|_| anyhow::anyhow!("render thread failed"))??;
                }
                Ok(())
            })?;
        }
    }
    let mut outlines = Outlines::default();
    let mut controls = Controls::default();
    let mut frames = Vec::with_capacity(count);
    for i in 0..count {
        let mut html = fs::read_to_string(dir(i).join(output))?;
        if interactive {
            let result: Publication =
                serde_json::from_str(&html).context("Invalid math_pdf paper output")?;
            html = result.html;
            controls = result.controls;
        }
        frames.push(Frame::read(&html, &mut outlines)?);
    }
    Ok((frames, outlines, controls))
}

// Only our companion is known to understand the series protocol.
// A custom renderer still needs just the original --html interface.
pub(super) fn renderer() -> Result<(PathBuf, bool)> {
    let exe = env::current_exe()?;
    let name = format!("math_pdf{}", env::consts::EXE_SUFFIX);
    let mut companion = exe.with_file_name(&name);
    if !companion.is_file() {
        // Cargo builds examples one level below the binaries.
        companion = exe.with_file_name("examples").join(name);
    }
    let custom = env::var_os("MATH_PDF").map(PathBuf::from);
    let renderer = custom
        .as_ref()
        .unwrap_or(&companion)
        .canonicalize()
        .context(
            "Install the complete Yulang package, build math_pdf with syntax,pdf or set MATH_PDF.",
        )?;
    let bundled = custom.is_none() || companion.canonicalize().is_ok_and(|p| p == renderer);
    Ok((renderer, bundled))
}
