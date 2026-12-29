//! Compare the ordinary manuscript, its bounded HTML and interactive states.
use super::{
    APP, Browser, PROJECT, dir,
    paper::{compare, renderer, select_fraction},
    run,
};
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path, process::Command};

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn bounded_paper_from_one_manuscript() -> Result<()> {
    let temp = dir()?;
    let source = Path::new(PROJECT).join("web/paper/projection.yu");
    let html = temp.path().join("projection.html");
    let original = temp.path().join("original.html");
    let mut tab = Browser::launch()?;
    let mut reference = Browser::launch()?;
    for browser in [&mut tab, &mut reference] {
        browser.viewport(360, 820, 1., "light")?;
    }
    run(Command::new(renderer()?)
        .arg("--html")
        .arg(&source)
        .arg(&original))?;
    reference.open(&original, false)?;
    run(Command::new(APP)
        .args(["paper", "--strip-source"])
        .arg(&source)
        .arg(&html))?;
    tab.open(&html, false)?;
    compare(&mut tab, &mut reference, false).context("ordinary HTML and the initial paper")?;
    tab.open(&html, true)?;
    let tested = tab.eval(&format!("({})()", include_str!("bounded.js")))?;
    ensure!(tested == true, "{tested}");
    ensure!(tab.scripts_requested.is_empty());
    select_fraction(&mut tab)?;
    tab.check_errors()?;

    run(Command::new(APP)
        .args(["paper", "--external-js", "--strip-source"])
        .arg(&source)
        .arg(&html))?;
    let server = super::server::Server::external_scripts(temp.path())?;
    tab.open_local(&format!("{}#d=7&k=3", server.url("projection")))?;
    ensure!(
        tab.eval(
            r#"(async () => {
        for (let i = 0; i < 250; i++) {
            const values = [...document.querySelectorAll('[data-bounded] output')];
            if (values.map(o => o.value).join() === '7,3') return true;
            await new Promise(done => setTimeout(done, 10));
        }
        return false;
    })()"#
        )? == true
    );
    let files = server.downloads();
    ensure!(
        files.len() == 2 && files[1].starts_with("yumark-events-"),
        "{files:?}"
    );
    tab.check_errors()
}

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn same_result_can_start_reading_another_input() -> Result<()> {
    let temp = dir()?;
    let source = temp.path().join("conditional.yu");
    let page = temp.path().join("conditional.html");
    fs::write(
        &source,
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::jlreq::*
use std::mark::inputs::*
my mode = slider "m" "切替" 0 1 0
my detail = slider "n" "値" 1 3 1
my shown = formula:
    my n = if value mode == 0: 1 else: value detail
    math {mathml:"<mn>%{n}</mn>",}
write_japanese(em=11, leading=18, chars=42, lines=41, manuscript::get())

...

値は $\shown;$。
"#,
    )?;
    run(Command::new(APP).arg("paper").arg(&source).arg(&page))?;
    let mut tab = Browser::launch()?;
    tab.open(&page, true)?;
    ensure!(
        tab.eval(
            r#"(async () => {
        const [mode, detail] = document.querySelectorAll("[data-bounded] input");
        const cell = () => document.querySelector("[data-paper-slot]");
        const original = cell();
        const change = async (field, value) => {
            field.value = value;
            field.dispatchEvent(new Event("input", {bubbles: true}));
            const out = field.parentElement.querySelector("output");
            for (let i = 0; i < 250 && +out.value !== value; i++)
                await new Promise(done => setTimeout(done, 10));
            if (+out.value !== value) throw Error("input timed out");
        };
        await change(mode, 1);
        if (cell() !== original) return false;
        await change(detail, 3);
        if (cell().querySelector("mn").textContent !== "3") return false;
        await change(mode, 0);
        await change(detail, 2);
        return cell() === original && original.querySelector("mn").textContent === "1";
    })()"#
        )? == true
    );
    tab.check_errors()
}

#[test]
#[ignore = "requires Chromium, bundled math_pdf and the typesetting fonts"]
fn shared_values_in_a_two_input_formula() -> Result<()> {
    let temp = dir()?;
    let source = Path::new(PROJECT).join("web/paper/rectangle.yu");
    let page = temp.path().join("rectangle.html");
    run(Command::new(APP)
        .args(["paper", "--strip-source"])
        .arg(&source)
        .arg(&page))?;
    let mut tab = Browser::launch()?;
    tab.viewport(360, 800, 1., "light")?;
    tab.open(&page, true)?;
    let result = tab.eval(&format!("({})()", include_str!("rectangle.js")))?;
    ensure!(result == true, "{result}");
    ensure!(tab.scripts_requested.is_empty());
    tab.check_errors()
}
