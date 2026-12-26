use super::{APP, Browser, PROJECT, dir, run};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

#[test]
#[ignore = "requires Chromium, release math_pdf and the typesetting fonts"]
fn published_papers() -> Result<()> {
    let mut live = Browser::launch()?;
    let mut reference = Browser::launch()?;
    for (source, values) in [
        ("main", [2, 10, 100, 1000]),
        ("panel", [2, 10, 100, 1000]),
        ("area", [2, 4, 8, 16]),
        ("threshold", [7, 41, 42, 80]),
    ] {
        exercise(&mut live, &mut reference, source, values)
            .with_context(|| format!("paper/{source}.yu"))?;
    }
    Ok(())
}

#[test]
#[ignore = "requires Chromium, release math_pdf and the typesetting fonts"]
fn numeric_sliders_match_independent_calculations() -> Result<()> {
    let temp = dir()?;
    let mut tab = Browser::launch()?;
    tab.viewport(320, 820, 1., "light")?;
    for (name, initial, first, last) in [("fourth", 9, 1, 60), ("cassini", 40, 35, 45)] {
        let source = Path::new(PROJECT).join(format!("web/paper/{name}.yu"));
        let page = temp.path().join(format!("{name}.html"));
        run(Command::new(APP)
            .args(["paper", "--strip-source", "--slider"])
            .arg(format!("n = {initial}"))
            .arg(source)
            .arg(&page)
            .args((first..=last).map(|n| format!("n = {n}"))))?;
        tab.open(&page, true)?;
        let check = include_str!("numbers.js");
        ensure!(tab.eval(&format!("({check})({name:?},{first},{last})"))? == true);
        ensure!(tab.scripts_requested.is_empty());
        tab.check_errors()?;
    }
    Ok(())
}

fn exercise(
    live: &mut Browser,
    reference: &mut Browser,
    name: &str,
    values: [i32; 4],
) -> Result<()> {
    let temp = dir()?;
    let root = temp.path();
    let source = Path::new(PROJECT).join(format!("web/paper/{name}.yu"));
    let renderer = renderer()?;
    let labels = values.map(|n| {
        if name == "threshold" {
            format!("{n} ms")
        } else {
            format!("n = {n}")
        }
    });
    let path = |i: usize| root.join(format!("static-{i}.html"));
    let buttons = root.join("buttons.html");
    let range = root.join("slider.html");
    run(Command::new(APP)
        .arg("paper")
        .arg(&source)
        .arg(&buttons)
        .args(&labels))?;
    run(Command::new(APP)
        .args(["paper", "--slider", &labels[1]])
        .arg(&source)
        .arg(&range)
        .args(&labels))?;
    for (i, label) in labels.iter().enumerate() {
        fs::write(root.join("yumark-choice.txt"), label)?;
        let mut cmd = Command::new(&renderer);
        if let Some(fonts) = env::var_os("YUMARK_FONTS") {
            cmd.env("YUMARK_FONTS", fs::canonicalize(fonts)?);
        }
        run(cmd
            .current_dir(root)
            .arg("--html")
            .arg(&source)
            .arg(path(i)))?;
    }
    for tab in [&mut *reference, &mut *live] {
        tab.viewport(960, 800, 1., "light")?;
    }
    live.open(&buttons, false)?;
    reference.open(&path(0), false)?;
    ensure!(live.eval("document.querySelector('[data-choices]').hidden")? == true);
    compare(live, reference, false).context("initial HTML without scripts")?;
    select_fraction(live).context("select a fraction without scripts")?;
    live.open(&buttons, true)?;
    live.eval("window.initialFormula=document.querySelector('[data-formula]');true")?;
    for width in [960, 375, 320] {
        live.viewport(width, 800, 1., "light")?;
        reference.viewport(width, 800, 1., "light")?;
        for i in [3, 1, 0, 2] {
            let n = values[i];
            let pressed=live.eval(&format!(r#"(()=>{{
                const b=[...document.querySelectorAll('button')].find(b=>b.textContent==={:?});
                b.click();
                return b.ariaPressed==='true' && document.querySelectorAll('button[aria-pressed=true]').length===1 &&
                    initialFormula.isConnected && document.documentElement.scrollWidth<=innerWidth;
            }})()"#,labels[i]))?;
            ensure!(pressed == true, "{} at {width}", labels[i]);
            let fractions = live.eval(
                r#"[...[...document.querySelectorAll('.equations')].at(-1).querySelectorAll('.rhs')]
                .flatMap(cell=>[...cell.querySelectorAll('mfrac')].slice(-1)
                .map(f=>Array.from(f.children,child=>Number(child.textContent))))"#,
            )?;
            let expected = if name == "area" {
                ensure!(
                    live.eval("document.querySelectorAll('svg[data-source] path').length")?
                        == 2 * n + 1
                );
                ensure!(
                    live.eval(&format!(
                        "document.body.innerText.includes('底辺を{n}等分')"
                    ))? == true
                );
                json!([[n - 1, 2 * n], [n + 1, 2 * n], [1, n]])
            } else if name == "threshold" {
                let (count, sum) = [(3, 120), (2, 113), (1, 72), (0, 0)][i];
                // N(t) is the complete numerator, including its argument.
                let terms = live.eval(
                    r#"(() => {
                        const rows = [...document.querySelectorAll('.equations')].at(-1);
                        const [ratio, total] = rows.querySelectorAll('.rhs');
                        return [ratio.querySelector('mfrac').firstElementChild.textContent,
                                Number(total.querySelector('mn').textContent)];
                    })()"#,
                )?;
                ensure!(terms == json!([format!("N({n})"), sum]), "{terms}");
                json!([[count, 3]])
            } else {
                json!([[1, n + 1], [n, n + 1], [1, n + 1]])
            };
            ensure!(fractions == expected, "{fractions} != {expected}");
            reference.open(&path(i), false)?;
            compare(live, reference, true)
                .with_context(|| format!("button {} at {width}", labels[i]))?;
        }
    }
    for tab in [&mut *live, &mut *reference] {
        tab.viewport(720, 1024, 1., "light")?;
        tab.send("Emulation.setEmulatedMedia", json!({"media":"print"}))?;
    }
    compare(live, reference, false).context("print the chosen value")?;
    for tab in [&mut *live, &mut *reference] {
        tab.viewport(320, 800, 1., "light")?;
    }
    live.open(&range, false)?;
    reference.open(&path(1), false)?;
    compare(live, reference, false).context("initial slider without scripts")?;
    live.open(&range, true)?;
    ensure!(live.eval("document.querySelector('input').value==='1' && document.querySelector('[data-choices]').offsetHeight<40 && !document.querySelector('template')")?==true);
    for i in [3, 0, 1, 2] {
        let label = live.eval(&format!(
            r#"(async()=>{{
            const input=document.querySelector('input');
            for(const n of [1,0,2,{i}]){{
                input.value=n;
                input.dispatchEvent(new Event('input',{{bubbles:true}}));
            }}
            const end=performance.now()+10000;
            while(document.querySelector('output').value!=={:?}){{
                if(performance.now()>end) throw Error('Slider timeout');
                await new Promise(r=>setTimeout(r,10));
            }}
            return input.getAttribute('aria-valuetext');
        }})()"#,
            labels[i]
        ))?;
        ensure!(label == labels[i]);
        reference.open(&path(i), false)?;
        compare(live, reference, true).with_context(|| format!("slider {}", labels[i]))?;
        select_fraction(live).with_context(|| format!("copy after selecting {}", labels[i]))?;
    }
    Ok(())
}

pub(super) fn renderer() -> Result<PathBuf> {
    env::var_os("MATH_PDF")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(APP)
                .parent()
                .unwrap()
                .join("examples")
                .join(format!("math_pdf{}", env::consts::EXE_SUFFIX))
        })
        .canonicalize()
        .context("build math_pdf or set MATH_PDF")
}

pub(super) fn select_fraction(tab: &mut Browser) -> Result<()> {
    let target = tab.eval(
        r#"(() => {
            const cell = [...document.querySelectorAll('.rhs[data-formula]')]
                .find(e => e.querySelector('mfrac') && e.getBoundingClientRect().width);
            const label = cell.querySelector('.yu-text');
            if (!label.innerText || label.innerText !== label.textContent ||
                !label.textContent.includes('/')) throw Error('unreadable fraction');
            cell.scrollIntoView({block: 'center', behavior: 'instant'});
            const box = cell.querySelector('svg').getBoundingClientRect();
            return [box.left + .4, box.right - .4, box.y + box.height / 2, label.textContent];
        })()"#,
    )?;
    let (start, end, y, label): (f64, f64, f64, String) = serde_json::from_value(target)?;
    for (event, x, buttons) in [
        ("mousePressed", start, 1),
        ("mouseMoved", (start + end) / 2., 1),
        ("mouseMoved", end, 1),
        ("mouseReleased", end, 0),
    ] {
        tab.send(
            "Input.dispatchMouseEvent",
            json!({"type": event, "x": x, "y": y, "button":"left", "buttons":buttons, "clickCount":1}),
        )?;
    }
    let selected = tab.eval("getSelection().toString()")?;
    ensure!(selected == label, "drag expected {label:?}, got {selected}");
    tab.eval("getSelection().removeAllRanges(); scrollTo(0, 0); true")?;
    Ok(())
}

pub(super) fn compare(live: &mut Browser, reference: &mut Browser, hide: bool) -> Result<()> {
    if hide {
        live.eval("document.querySelector('[data-choices]').hidden=true")?;
    }
    let actual = live.picture()?;
    if hide {
        live.eval("document.querySelector('[data-choices]').hidden=false")?;
    }
    let expected = reference.picture()?;
    for tab in [live, reference] {
        tab.check_errors()?;
        ensure!(tab.scripts_requested.is_empty());
    }
    ensure!(actual == expected, "screen differs from math_pdf --html");
    Ok(())
}
