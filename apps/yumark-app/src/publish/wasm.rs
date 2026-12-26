//! Prepare the checked Wasm instance at publication time. The browser
//! receives the common module and only the memory changed by this app.
use super::{Assets, WebMode, pack};
use anyhow::Result;
use yumark_app::App;

#[cfg(not(all(yumark_bundled_web, yumark_bundled_paper)))]
mod build;
mod snapshot;

pub(super) type Draft = Vec<Option<String>>;

pub(super) fn loader(
    source: &str,
    app: &App,
    assets: Assets<'_>,
    mode: WebMode,
    external: bool,
) -> Result<String> {
    let frame = app.screen_json().map_err(anyhow::Error::msg)?;
    #[cfg(yumark_bundled_web)]
    let runtime = bundled(include_bytes!(concat!(
        env!("OUT_DIR"),
        "/yumark-web.wasm.gz"
    )))?;
    #[cfg(not(yumark_bundled_web))]
    let runtime = build::compile("yumark-web", "yumark_web")?;
    let ready = snapshot::prepare(&runtime.0, source, &frame, &[])?;
    publish(runtime.1, "app", &ready.image, assets, mode, external)
}

pub(super) fn paper(
    seed: &str,
    html: &str,
    presets: &[Draft],
    assets: Assets<'_>,
    mode: WebMode,
    external: bool,
) -> Result<String> {
    #[cfg(yumark_bundled_paper)]
    let runtime = bundled(include_bytes!(concat!(
        env!("OUT_DIR"),
        "/yumark-paper.wasm.gz"
    )))?;
    #[cfg(not(yumark_bundled_paper))]
    let runtime = build::compile("yumark-paper", "yumark_paper")?;
    let ready = snapshot::prepare(&runtime.0, seed, html, presets)?;
    let mut loader = publish(runtime.1, "paper", &ready.image, assets, mode, external)?;
    if !presets.is_empty() {
        // Keys contain only digits, line endings and nulls. All markup
        // travels as gzip/base64, never as executable script text.
        let keys = serde_json::to_string(presets)?.replace('<', "\\u003c");
        let data = pack(&serde_json::to_vec(&ready.results)?)?;
        loader.push_str(&format!(
            "\nconst presetKeys = {keys}, packedPresets = \"{data}\";\n"
        ));
        loader.push_str(include_str!("../../web/paper/preset.js"));
    }
    Ok(loader)
}

#[cfg(any(yumark_bundled_web, yumark_bundled_paper))]
fn bundled(gzip: &[u8]) -> Result<(Vec<u8>, String)> {
    use base64::{Engine, prelude::BASE64_STANDARD};
    use std::io::Read;
    let mut wasm = Vec::new();
    flate2::read::GzDecoder::new(gzip).read_to_end(&mut wasm)?;
    Ok((wasm, BASE64_STANDARD.encode(gzip)))
}

fn publish(
    code: String,
    part_name: &str,
    image: &[u8],
    assets: Assets<'_>,
    mode: WebMode,
    external: bool,
) -> Result<String> {
    let worker = include_str!("../../web/worker.js");
    let state = pack(image)?;
    if mode == WebMode::Standalone {
        let data = serde_json::to_string(&(worker, [code, state]))?.replace('<', "\\u003c");
        return Ok(format!("function loadRuntime() {{ boot(...{data}); }}"));
    }

    // A separate worker script can be served under its own CSP. A Blob worker
    // inherits the page's policy and is needed only for portable file: pages.
    let code = if external {
        let url = assets.javascript("worker", worker)?;
        serde_json::to_string(&(serde_json::json!({"url": url}), code))?
    } else {
        serde_json::to_string(&(worker, code))?
    };
    let part = |name: &str, data: String| -> Result<String> {
        let js = format!("document.currentScript.payload = {data};");
        assets.javascript(name, &js)
    };
    let files = [
        part("code", code)?,
        part(part_name, serde_json::to_string(&state)?)?,
    ];
    Ok(format!(
        "const runtimeParts = {};\n{}",
        serde_json::to_string(&files)?,
        include_str!("../../web/loader.js")
    ))
}

#[cfg(all(test, yumark_bundled_web))]
#[test]
fn mismatched_initial_screens_leave_no_runtime_files() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = tempfile::tempdir().unwrap();
            let temp = tempfile::tempdir().unwrap();
            let app = App::new(include_str!("../../examples/latency.yu")).unwrap();
            let error = loader(
                include_str!("../../examples/book.yu"),
                &app,
                Assets {
                    temp: temp.path(),
                    dir: dir.path(),
                },
                WebMode::Split,
                true,
            )
            .unwrap_err();
            assert!(error.to_string().contains("initial screens do not agree"));
            assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
        })
        .unwrap()
        .join()
        .unwrap();
}
