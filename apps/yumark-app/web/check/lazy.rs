//! Observe the requests as well as the final cells. A cached response can
//! otherwise hide an accidental second load or a stale update.
use super::{APP, Browser, PROJECT, dir, paper::select_fraction, run, server::Server};
use anyhow::{Result, ensure};
use serde_json::json;
use std::{fs, path::Path, process::Command};

fn publish(dir: &Path, name: &str, external: bool) -> Result<()> {
    run(Command::new(APP)
        .args(["paper", "--lazy-data", "--strip-source"])
        .args(external.then_some("--external-js"))
        .arg(Path::new(PROJECT).join(format!("web/paper/{name}.yu")))
        .arg(dir.join(format!("{name}.html"))))
}

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn one_download_for_a_drag_and_all_subsequent_changes() -> Result<()> {
    let temp = dir()?;
    publish(temp.path(), "projection", false)?;
    let host = Server::start(temp.path())?;
    let mut tab = Browser::launch()?;
    tab.viewport(360, 820, 1., "light")?;
    tab.open_local(&format!("{}#d=10&k=4", host.url("projection")))?;
    ensure!(host.downloads() == ["projection.html"]);
    ensure!(tab.scripts_requested.is_empty());
    select_fraction(&mut tab)?;

    // The existing drag checks start three edits and follow an ordinary
    // anchor before yielding. Hold the data until we have seen that state.
    tab.eval(&format!(
        "window.drag = ({})(), true",
        include_str!("bounded.js")
    ))?;
    host.wait_for_script()?;
    ensure!(
        tab.eval(r#"
            location.hash === '#p3' && !!document.querySelector('[data-bounded][aria-busy=true]') &&
            [...document.querySelectorAll('[data-bounded] input')].map(f => f.value).join() === '2,2' &&
            [...document.querySelectorAll('[data-bounded] output')].map(f => f.value).join() === '10,4' &&
            document.querySelector('g[data-paper-slot]').textContent.endsWith('d = 10')
        "#)? == true
    );
    host.release();
    ensure!(tab.eval("window.drag")? == true);
    let files = host.downloads();
    ensure!(
        files.len() == 2 && files[1].starts_with("yumark-choices-"),
        "{files:?}"
    );
    ensure!(tab.scripts_requested.len() == 1);
    tab.check_errors()
}

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn shared_events_and_retrying_a_failed_deep_link() -> Result<()> {
    let temp = dir()?;
    publish(temp.path(), "projection", true)?;
    publish(temp.path(), "rectangle", true)?;
    let host = Server::external_scripts(temp.path())?;
    let mut tab = Browser::launch()?;
    tab.viewport(360, 820, 1., "light")?;
    tab.send(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({"source":r#"
            window.violations = [];
            addEventListener('securitypolicyviolation', e => violations.push(e.effectiveDirective));
        "#}),
    )?;
    tab.open_local(&format!("{}#p3", host.url("rectangle")))?;
    let files = host.downloads();
    ensure!(
        files.len() == 2 && files[1].starts_with("yumark-events-"),
        "{files:?}"
    );
    ensure!(tab.eval(&format!("({})()", include_str!("rectangle.js")))? == true);
    ensure!(tab.eval("violations")? == json!([]));
    host.fail_next_payload();
    tab.open_local(&format!("{}#d=7&k=3", host.url("projection")))?;
    ensure!(tab.eval(&format!("({})()", include_str!("retry.js")))? == true);
    ensure!(tab.eval("violations")? == json!([]));
    let errors = std::mem::take(&mut tab.response_errors);
    ensure!(
        matches!(&errors[..],[(503,url)] if url.contains("/yumark-choices-")),
        "{errors:?}"
    );
    let files = host.downloads();
    ensure!(
        matches!(&files[..], [_, _, tiles, page, first, retry]
            if page == "projection.html" && tiles.starts_with("yumark-choices-")
                && tiles != first && first == retry && first.starts_with("yumark-choices-")),
        "{files:?}"
    );
    tab.check_errors()
}

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn a_local_copy_can_recover_after_returning_to_the_initial_value() -> Result<()> {
    let temp = dir()?;
    publish(temp.path(), "rectangle", false)?;
    let page = temp.path().join("rectangle.html");
    let mut tab = Browser::launch()?;
    tab.open(&page, false)?;
    let initial = tab.picture()?;
    tab.open(&page, true)?;
    ensure!(tab.scripts_requested.is_empty());
    let name = tab.eval("document.querySelector('[data-bounded]').dataset.variants")?;
    let file = temp.path().join(name.as_str().unwrap());
    let bytes = fs::read(&file)?;
    fs::remove_file(&file)?;
    // The first request will fail when no change is pending anymore.
    ensure!(
        tab.eval(
            r#"(async () => {
            const bar = document.querySelector('[data-bounded]');
            const d = bar.querySelector('input');
            const original = document.querySelector('g[data-paper-slot]');
            for (const n of [6, 9]) {
                d.value = n;
                d.dispatchEvent(new Event("input", {bubbles:true}));
            }
            for (let i = 0; i < 250 && bar.hasAttribute('aria-busy'); i++)
                await new Promise(done => setTimeout(done, 10));
            return !bar.hidden && !bar.hasAttribute('aria-busy') && original.isConnected;
        })()"#
        )? == true
    );
    fs::write(file, bytes)?;
    ensure!(tab.eval(&format!("({})()", include_str!("rectangle.js")))? == true);
    ensure!(tab.scripts_requested.len() == 2);
    tab.send(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({"source": "window.DecompressionStream = undefined"}),
    )?;
    tab.open(&page, true)?;
    ensure!(tab.scripts_requested.is_empty() && initial == tab.picture()?);
    tab.check_errors()
}
