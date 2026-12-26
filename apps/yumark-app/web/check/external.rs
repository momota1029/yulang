//! Serve a page without inline script or Blob workers. Only the separate
//! worker's response permits WebAssembly compilation.
use super::{APP, Browser, PROJECT, dir, interact, run, server::Server};
use anyhow::{Result, ensure};
use serde_json::json;
use std::{fs, path::Path, process::Command};

#[test]
#[ignore = "requires Chromium, math_pdf, fonts and the WebAssembly runtime"]
fn pages_with_external_scripts() -> Result<()> {
    let out = dir()?;
    for name in ["latency", "variance"] {
        run(Command::new(APP)
            .args(["web", "--external-js"])
            .args((name == "variance").then_some("--precompute"))
            .arg(Path::new(PROJECT).join(format!("examples/{name}.yu")))
            .arg(out.path().join(format!("{name}.html"))))?;
    }
    for name in ["plain", "slider", "buttons"] {
        let mut cmd = Command::new(APP);
        cmd.args(["paper", "--strip-source", "--external-js"]);
        if name == "slider" {
            cmd.args(["--slider", "41 ms"]);
        }
        cmd.arg(Path::new(PROJECT).join("web/paper/threshold.yu"))
            .arg(out.path().join(format!("{name}.html")));
        if name != "plain" {
            cmd.args(["41 ms", "42 ms"]);
        }
        run(&mut cmd)?;
    }
    let server = Server::external_scripts(out.path())?;
    let mut tab = Browser::launch()?;
    tab.viewport(375, 820, 1., "light")?;
    tab.send(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({"source":r#"
            window.violations = [];
            addEventListener('securitypolicyviolation', e => violations.push(e.effectiveDirective));
        "#}),
    )?;
    for name in ["plain", "slider", "buttons", "variance", "latency"] {
        let html = fs::read_to_string(out.path().join(format!("{name}.html")))?;
        ensure!(!html.contains("<script>"));
        ensure!(html.contains("<script src=") == (name != "plain"));
        tab.open_local(&server.url(name))?;
        ensure!(
            server
                .downloads()
                .iter()
                .all(|f| f.ends_with(".html") || f.starts_with("yumark-events-"))
        );
        match name {
            "plain" => ensure!(tab.eval("!!document.querySelector('mfrac')")? == true),
            "variance" | "latency" => interact(&mut tab, name)?,
            _ => {
                let updated = tab.eval(r#"(async () => {
                    const bar = document.querySelector('[data-choices]');
                    const total = () => document.querySelectorAll('.equations .rhs')[1].querySelector('mn');
                    if (bar.hidden || total().textContent !== '113') return false;
                    const slider = bar.querySelector('input');
                    if (slider) {
                        slider.value = 1;
                        slider.dispatchEvent(new Event('input'));
                    } else bar.querySelectorAll('button')[1].click();
                    for (let i = 0; i < 120; i++) {
                        if (total().textContent === '72') return true;
                        await new Promise(r => setTimeout(r, 20));
                    }
                    return false;
                })()"#)?;
                ensure!(updated == true, "failed to update {name}");
            }
        }
        tab.ready()?;
        ensure!(
            tab.eval("violations")? == json!([]),
            "policy violation in {name}"
        );
        tab.check_errors()?;
    }
    let downloads = server.downloads();
    for part in ["worker", "code", "app"] {
        let prefix = format!("yumark-{part}-");
        ensure!(
            downloads.iter().filter(|s| s.starts_with(&prefix)).count() == 1,
            "{downloads:?}"
        );
    }
    Ok(())
}
