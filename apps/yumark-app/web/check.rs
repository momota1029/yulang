//! Native publisher and browser integration checks for the documented examples.
//! Run with cargo test --release -p yumark-app --test yumark_web -- --ignored.
#![cfg(not(target_arch = "wasm32"))]

#[path = "check/bounded.rs"]
mod bounded;
#[path = "check/browser.rs"]
mod browser;
#[path = "check/embedded.rs"]
mod embedded;
#[path = "check/external.rs"]
mod external;
#[path = "check/heap.rs"]
mod heap;
#[path = "check/input.rs"]
mod input;
#[path = "check/lazy.rs"]
mod lazy;
#[path = "check/paper.rs"]
mod paper;
#[path = "check/server.rs"]
mod server;

use anyhow::{Context, Result, ensure};
use browser::Browser;
use serde_json::json;
use std::{env, path::Path, process::Command};

const APP: &str = env!("CARGO_BIN_EXE_yumark-app");
const PROJECT: &str = env!("CARGO_MANIFEST_DIR");

fn dir() -> Result<tempfile::TempDir> {
    // A confined Chromium may see a different /tmp.
    Ok(tempfile::Builder::new()
        .prefix("yumark-check-")
        .tempdir_in(env::home_dir().context("home directory")?)?)
}

fn run(command: &mut Command) -> Result<()> {
    let reply = command.output().with_context(|| format!("{command:?}"))?;
    ensure!(
        reply.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&reply.stderr)
    );
    Ok(())
}

#[test]
#[ignore = "requires Chromium"]
fn stream_boundaries() -> Result<()> {
    let mut tab = Browser::launch()?;
    let source = format!(
        "(async self => {{ {}\n{}\n }})({{}})",
        include_str!("worker.js"),
        include_str!("check/worker.js")
    );
    ensure!(tab.eval(&source)? == true);
    tab.check_errors()
}

fn interact(tab: &mut Browser, case: &str) -> Result<()> {
    let result = tab
        .eval(&format!("({})({case:?})", include_str!("check/apps.js")))
        .with_context(|| format!("exercise {case}"))?;
    ensure!(result == true, "{case}: {result}");
    Ok(())
}

#[test]
#[ignore = "requires Chromium and either a bundled runtime or the wasm32-unknown-unknown target"]
fn published_apps() -> Result<()> {
    let output = dir()?;
    let path = |name: &str| output.path().join(format!("{name}.html"));
    for (name, mode) in [
        ("latency", None),
        ("book", None),
        ("variance", Some("--precompute")),
        ("studio", Some("--standalone")),
    ] {
        run(Command::new(APP)
            .arg("web")
            .args(mode)
            .arg(Path::new(PROJECT).join(format!("examples/{name}.yu")))
            .arg(path(name)))?;
    }
    let mut tab = Browser::launch()?;
    tab.viewport(375, 800, 1., "light")?;
    tab.open(&path("latency"), false)?;
    ensure!(tab.eval("document.querySelector('output').innerText")? == "3 件中 2 件\n合計 113 ms");
    ensure!(
        tab.eval("document.querySelector('[data-id=log]').value.startsWith('GET /api/users')")?
            == true
    );
    tab.open(&path("variance"), false)?;
    ensure!(
        tab.eval("document.querySelector('[data-id=scaled]').innerText")? == "Var(√n X₁) = 2/3"
    );
    ensure!(
        tab.eval("[...document.querySelectorAll('button')].some(b=>b.checkVisibility())")? == false
    );
    tab.send(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({"source":r#"
        window.workersCreated = 0;
        window.Worker = new Proxy(Worker,{construct(target,args) {
            workersCreated++;
            return Reflect.construct(target,args);
        }});"#}),
    )?;
    for (case, expected) in [
        ("book", 2),
        ("studio", 0),
        ("latency", 2),
        ("variance", 0),
        ("reload", 0),
    ] {
        let name = if case == "reload" { "book" } else { case };
        tab.open(&path(name), true)?;
        ensure!(tab.scripts_requested.is_empty(), "{case} eager load");
        ensure!(tab.eval("workersCreated")? == 0, "{case} eager worker");
        ensure!(tab.eval("document.querySelector('[role=alert]').textContent")? == "");
        interact(&mut tab, case)?;
        ensure!(
            tab.eval("document.documentElement.scrollWidth<=innerWidth")? == true,
            "{case} overflow"
        );
        ensure!(
            tab.scripts_requested.len() == expected,
            "{case}: {:?}",
            tab.scripts_requested
        );
        tab.check_errors()?;
    }
    let server = server::Server::start(output.path())?;
    tab.open_local(&server.url("latency"))?;
    ensure!(server.downloads() == ["latency.html"]);
    interact(&mut tab, "first")?;
    server.wait_for_script()?;
    interact(&mut tab, "newer")?;
    server.release();
    interact(&mut tab, "drain")?;
    tab.open_local(&server.url("book"))?;
    interact(&mut tab, "same-runtime")?;
    tab.check_errors()?;
    let downloads = server.downloads();
    for (prefix, count) in [("yumark-code-", 1), ("yumark-app-", 2)] {
        ensure!(
            downloads
                .iter()
                .filter(|file| file.starts_with(prefix))
                .count()
                == count,
            "{downloads:?}"
        );
    }
    drop(tab);
    let mut retry = Browser::launch()?;
    server.fail_next_payload();
    retry.open_local(&server.url("latency"))?;
    interact(&mut retry, "retry")?;
    let errors = std::mem::take(&mut retry.response_errors);
    ensure!(
        matches!(&errors[..],[(503,url)] if url.contains("/yumark-app-")),
        "{errors:?}"
    );
    retry.check_errors()
}
