//! Freeze the one HTML response inside each trailing data block. Neither cache
//! hits nor a fast loopback connection can hide a dependency on the tail.
use super::{APP, Browser, PROJECT, dir, run, server::Server};
use anyhow::{Result, ensure};
use serde_json::json;
use std::{
    fs,
    path::Path,
    process::Command,
    thread,
    time::{Duration, Instant},
};

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn one_response_with_early_edits_and_no_stale_replacement() -> Result<()> {
    let temp = dir()?;
    let page = temp.path().join("projection.html");
    run(Command::new(APP)
        .args(["paper", "--strip-source"])
        .arg(Path::new(PROJECT).join("web/paper/projection.yu"))
        .arg(&page))?;
    ensure!(fs::read_dir(temp.path())?.count() == 1);
    let host = Server::partial_html(temp.path())?;
    let mut tab = Browser::launch()?;
    tab.viewport(360, 820, 1., "light")?;
    tab.send("Network.setBlockedURLs", json!({"urls":["https://*"]}))?;
    let url = host.url("projection");
    let nav = tab.send("Page.navigate", json!({"url":url}))?;
    ensure!(nav["errorText"].is_null(), "{nav}");
    let end = Instant::now() + Duration::from_secs(10);
    // Navigation can destroy the old execution context between two polls.
    while !tab
        .eval("!!document.querySelector('[data-bounded]:not([hidden])')")
        .is_ok_and(|v| v == true)
    {
        ensure!(
            Instant::now() < end,
            "controls were waiting for the full response"
        );
        thread::sleep(Duration::from_millis(10));
    }
    ensure!(tab.eval(&format!("({})()", include_str!("embedded.js")))? == true);
    ensure!(host.downloads() == ["projection.html"]);
    host.send_middle();
    ensure!(tab.eval("window.middlePaper()")? == true);
    host.release();
    ensure!(tab.eval("window.finishPaper()")? == true);
    tab.send(
        "Network.setBlockedURLs",
        json!({"urls":["http://*","https://*"]}),
    )?;
    ensure!(tab.eval(&format!("({})()", include_str!("bounded.js")))? == true);
    ensure!(host.downloads() == ["projection.html"] && tab.scripts_requested.is_empty());

    // A saved, truncated response still has enough data for the first step.
    let html = fs::read_to_string(&page)?;
    let marker = r#" data-paper-rest="0">"#;
    let (head, _) = html.split_once(marker).unwrap();
    fs::write(&page, format!("{head}{marker}H4sI"))?;
    tab.open(&page, true)?;
    ensure!(tab.eval(r#"(async () => {
        const bar = document.querySelector("[data-bounded]");
        const [d] = bar.querySelectorAll("input");
        const old = [...document.querySelectorAll("[data-paper-slot]")];
        const edit = async (n, expected) => {
            d.value = n;
            d.dispatchEvent(new Event("input", {bubbles: true}));
            for (let i = 0; i < 250; ++i) {
                if (+d.value === expected && +bar.querySelector("output").value === expected &&
                    !bar.hasAttribute('aria-busy')) return;
                await new Promise(done => setTimeout(done, 10));
            }
            throw Error("failed to recover from an incomplete copy");
        };
        await edit(8, 10);
        if (!old.every(node => node.isConnected)) return false;
        await edit(11, 11);
        return bar.isConnected && document.querySelector("g[data-paper-slot]").textContent.endsWith("d = 11");
    })()"#)? == true);
    ensure!(tab.scripts_requested.is_empty());
    tab.check_errors()
}
