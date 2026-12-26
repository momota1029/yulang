//! Re-typeset an edited manuscript independently using the normal renderer.
//! Compare the complete page, including the graph, text and formula positions.
use super::{APP, Browser, PROJECT, dir, paper, run, server::Server};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::{env, fs, path::Path, process::Command};

fn publish(root: &Path, name: &str, options: &[&str]) -> Result<()> {
    run(Command::new(APP)
        .args([
            "paper",
            "--strip-source",
            "--input",
            "下限（ms）=limit.txt",
            "--input",
            "アクセスログ=requests.txt",
        ])
        .args(options)
        .arg(Path::new(PROJECT).join("web/paper/response.yu"))
        .arg(root.join(format!("{name}.html"))))
}

fn interact(tab: &mut Browser, action: &str) -> Result<()> {
    let result = tab.eval(&format!("({})({action:?})", include_str!("input.js")))?;
    ensure!(result == true, "{action}: {result}");
    tab.check_errors()
}

#[test]
#[ignore = "requires Chromium, math_pdf, fonts and a paper runtime"]
fn editable_paper() -> Result<()> {
    let temp = dir()?;
    let root = temp.path();
    let source = Path::new(PROJECT).join("web/paper");
    let renderer = paper::renderer()?;
    // resource::read resolves siblings of the manuscript. Keep reference
    // data under the copied page, independent of the publisher's inputs.
    let article = root.join("response.yu");
    fs::copy(source.join("response.yu"), &article)?;
    let initial = fs::read_to_string(source.join("requests.txt"))?;
    let edited = format!("{}\nGET /api/猫 took 68 ms", initial.trim_end());
    for (name, limit, log) in [("base", "41", initial), ("edited", "50", edited)] {
        fs::write(root.join("requests.txt"), log)?;
        fs::write(root.join("limit.txt"), format!("{limit}\n"))?;
        let mut cmd = Command::new(&renderer);
        if let Some(fonts) = env::var_os("YUMARK_FONTS") {
            cmd.env("YUMARK_FONTS", fs::canonicalize(fonts)?);
        }
        run(cmd
            .current_dir(root)
            .arg("--html")
            .arg(&article)
            .arg(root.join(format!("{name}.html"))))?;
    }
    publish(root, "response", &[])?;
    let page = root.join("response.html");
    let mut live = Browser::launch()?;
    let mut reference = Browser::launch()?;
    for width in [960, 375, 320] {
        for tab in [&mut live, &mut reference] {
            tab.viewport(width, 820, 1., "light")?;
        }
        live.open(&page, false)?;
        reference.open(&root.join("base.html"), false)?;
        ensure!(
            live.picture()? == reference.picture()?,
            "static paper at {width}"
        );
        ensure!(live.scripts_requested.is_empty());
        paper::select_fraction(&mut live).context("from static paper")?;
        live.open(&page, true)?;
        ensure!(live.scripts_requested.is_empty());
        interact(&mut live, "change")?;
        ensure!(
            live.scripts_requested.len() == 2,
            "{:?}",
            live.scripts_requested
        );
        paper::select_fraction(&mut live).context("after input")?;
        reference.open(&root.join("edited.html"), false)?;
        live.eval(
            "document.querySelector('[data-paper-input]').hidden = true; scrollTo(0,0); true",
        )?;
        ensure!(
            live.picture()? == reference.picture()?,
            "recomputed paper at {width}"
        );
        live.eval("document.querySelector('[data-paper-input]').hidden = false")?;
        interact(&mut live, "recover")?;
        ensure!(live.scripts_requested.len() == 2);
        reference.check_errors()?;
    }
    let offline = root.join("offline.html");
    publish(root, "offline", &["--standalone"])?;
    live.open(&offline, true)?;
    interact(&mut live, "all")?;
    ensure!(live.scripts_requested.is_empty());
    Ok(())
}

#[test]
#[ignore = "requires Chromium, math_pdf, fonts and a paper runtime"]
fn numeric_presets_then_live_edits() -> Result<()> {
    let temp = dir()?;
    publish(temp.path(), "fast", &["--preset", "42", "--preset", "50"])?;
    let mut tab = Browser::launch()?;
    tab.viewport(375, 820, 1., "light")?;
    tab.open(&temp.path().join("fast.html"), true)?;
    interact(&mut tab, "preset")?;
    ensure!(tab.scripts_requested.is_empty());
    paper::select_fraction(&mut tab).context("from a preset")?;
    interact(&mut tab, "mixed")?;
    ensure!(tab.scripts_requested.len() == 2);
    Ok(())
}

#[test]
#[ignore = "requires Chromium, math_pdf, fonts and a paper runtime"]
fn paper_external_scripts() -> Result<()> {
    let temp = dir()?;
    publish(temp.path(), "response", &["--external-js"])?;
    let page = fs::read_to_string(temp.path().join("response.html"))?;
    ensure!(page.contains("<script src=") && !page.contains("<script>"));
    let host = Server::external_scripts(temp.path())?;
    let mut tab = Browser::launch()?;
    tab.viewport(375, 820, 1., "light")?;
    tab.send(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({"source":r#"
        window.violations = [];
        addEventListener('securitypolicyviolation', e => violations.push(e.effectiveDirective));
    "#}),
    )?;
    tab.open_local(&host.url("response"))?;
    ensure!(
        host.downloads()
            .iter()
            .all(|f| f.ends_with(".html") || f.starts_with("yumark-events-"))
    );
    interact(&mut tab, "all")?;
    ensure!(tab.eval("violations")? == json!([]));
    let downloads = host.downloads();
    for part in ["events", "worker", "code", "paper"] {
        let prefix = format!("yumark-{part}-");
        ensure!(
            downloads.iter().filter(|s| s.starts_with(&prefix)).count() == 1,
            "{downloads:?}"
        );
    }
    drop(tab);
    // A failed state download must not discard the draft. A fresh worker
    // has only the initial data, even after loading the shared code once.
    let mut retry = Browser::launch()?;
    host.fail_next_payload();
    retry.open_local(&host.url("response"))?;
    let result = retry.eval(&format!("({})(\"retry\")", include_str!("input.js")))?;
    ensure!(result == true);
    let errors = std::mem::take(&mut retry.response_errors);
    ensure!(
        matches!(&errors[..],[(503,url)] if url.contains("/yumark-paper-")),
        "{errors:?}"
    );
    retry.check_errors()
}

#[test]
#[ignore = "requires math_pdf, fonts and a paper runtime"]
fn a_rejected_preset_leaves_the_previous_publication_intact() -> Result<()> {
    let temp = dir()?;
    let live = temp.path().join("live.html");
    fs::write(&live, "previous")?;
    let output = Command::new(APP)
        .args([
            "paper", "--input", "p.txt", "--input", "q.txt", "--preset", "2,1", "--preset", "2,0",
        ])
        .arg(Path::new(PROJECT).join("web/paper/circle.yu"))
        .arg(&live)
        .output()?;
    let message = String::from_utf8_lossy(&output.stderr);
    ensure!(
        !output.status.success() && message.contains("preset 2"),
        "{message}"
    );
    ensure!(fs::read_to_string(live)? == "previous");
    ensure!(fs::read_dir(temp.path())?.count() == 1);
    Ok(())
}

#[test]
#[ignore = "requires Chromium, math_pdf, fonts and a paper runtime"]
fn reflect_the_point_on_the_circle() -> Result<()> {
    let temp = dir()?;
    let root = temp.path();
    let source = Path::new(PROJECT).join("web/paper/circle.yu");
    let live = root.join("live.html");
    let native = root.join("copy.yu");
    let reflected = root.join("reflected.html");
    run(Command::new(APP)
        .args([
            "paper",
            "--strip-source",
            "--input",
            "分子=p.txt",
            "--input",
            "分母=q.txt",
            "--preset",
            "2,1",
            "--preset",
            "1,1",
        ])
        .arg(&source)
        .arg(&live))?;
    fs::copy(&source, &native)?;
    fs::write(root.join("p.txt"), "2\n")?;
    fs::write(root.join("q.txt"), "1\n")?;
    run(Command::new(paper::renderer()?)
        .current_dir(root)
        .arg("--html")
        .arg(&native)
        .arg(&reflected))?;
    let mut a = Browser::launch()?;
    let mut b = Browser::launch()?;
    for tab in [&mut a, &mut b] {
        tab.viewport(320, 760, 1., "light")?;
    }
    a.open(&live, true)?;
    b.open(&reflected, false)?;
    let check = include_str!("circle.js");
    ensure!(a.eval(&format!("({check})('change')"))? == true);
    ensure!(
        a.scripts_requested.is_empty(),
        "preset triggered a download"
    );
    a.eval("document.querySelector('[data-paper-input]').hidden=true")?;
    ensure!(
        a.picture()? == b.picture()?,
        "reflected point and negative numerator"
    );
    a.open(&live, true)?;
    ensure!(a.eval(&format!("({check})('all')"))? == true);
    ensure!(a.scripts_requested.len() == 2);
    a.check_errors()?;
    b.check_errors()?;
    Ok(())
}
