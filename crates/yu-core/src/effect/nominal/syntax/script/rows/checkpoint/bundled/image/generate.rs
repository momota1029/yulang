//! Native build tool. Each checked entry is compiled independently with
//! an empty cache. Publish only after the whole compilation succeeds.
use super::*;
use std::cell::Cell;

thread_local! {
    static BUILD: Cell<bool> = const { Cell::new(false) };
    pub(super) static STAGES: RefCell<Vec<delayed::Stage>> = const { RefCell::new(Vec::new()) };
    static INPUT: RefCell<Option<(Key, Owners)>> = const { RefCell::new(None) };
    #[cfg(test)]
    pub(super) static TEST: RefCell<Option<Rc<[u8]>>> = const { RefCell::new(None) };
}

#[cfg(test)]
pub(super) fn test_image() -> Option<Rc<[u8]>> {
    TEST.with_borrow(Clone::clone)
}

pub(super) fn recording(d: &Driver<'_>, key: &Context) -> bool {
    if !BUILD.get() {
        return false;
    }
    let values = owners(d);
    INPUT.replace(Key::new(d, key, &values).map(|k| (k, values)));
    true
}

pub(super) fn record(lib: &Prelude, source: Arc<str>, run: bool) -> Result<Vec<u8>, String> {
    LAST.take();
    INPUT.take();
    STAGES.take();
    BUILD.set(true);
    let checked = if run {
        lib.run_selected(source, None, true, true, |_| Ok(Vec::new()))
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    } else {
        lib.compile_script(source)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    };
    BUILD.set(false);
    let stages = STAGES.take();
    checked?;
    let (key, values) = INPUT.take().ok_or("no independent standard programs")?;
    let (context, saved) = LAST.take().ok_or("no closed standard headers")?;
    let first = Stored::save(&context, saved).ok_or("unsupported standard plans")?;
    let external: Vec<_> = values.iter().map(|(_, s)| s).collect();
    // One owner graph preserves shared call targets across initializer cuts.
    let encode = |steps: &[delayed::Stage]| {
        dispatch::encode(&external, || postcard::to_stdvec(&(&first, steps)).ok())
    };
    let payload = encode(&stages)
        .or_else(|| encode(&[]))
        .ok_or("unsupported standard calls")?;
    let index = postcard::to_stdvec(&key).map_err(|e| e.to_string())?;
    postcard::to_stdvec(&(index, payload)).map_err(|e| e.to_string())
}

impl Prelude {
    /// Build input for the matching native compiler. No script is run.
    #[doc(hidden)]
    pub fn standard_headers() -> Result<Vec<u8>, String> {
        use sha2::{Digest, Sha256};
        let lib = Self::standard().map_err(|e| format!("{e:?}"))?;
        let mut bytes = Vec::new();
        for (name, imports, body) in [
            ("stats", "use std::stats::*", "say: mean [1.0,3.0]"),
            (
                "series",
                "use std::stats::series::*",
                "say: rolling_mean 2 [1.0,3.0]",
            ),
            ("methods", "use std::stats::methods::*", "say 1"),
            ("dataframe", "use std::stats::dataframe::*", "say 1"),
            (
                "frames",
                "use std::stats::dataframe::*\nuse std::stats::frame_groups::*",
                "say 1",
            ),
            (
                "typeset",
                "use std::mark::format::*\nuse std::mark::typeset::*",
                PAPER,
            ),
            ("article", ARTICLE, PAPER),
            ("article-math", ARTICLE, MATH),
            ("plain-math", PLAIN, MATH),
            ("plain-article", PLAIN, PAPER),
            (
                "jlreq",
                "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::article::*\nuse std::mark::jlreq::*",
                PAPER,
            ),
            (
                "ams",
                "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::*",
                PAPER,
            ),
            (
                "report",
                "use std::stats::*\nuse std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::article::*",
                PAPER,
            ),
            (
                "pcatools",
                "use std::bioc::*\nuse std::bioc::pcatools::*",
                "say 1",
            ),
        ] {
            let source: Arc<str> = format!("{imports}\n{body}").into();
            for run in [false, true] {
                let part = record(lib, source.clone(), run)
                    .map_err(|e| format!("{name} (run={run}): {e}"))?;
                eprintln!("standard headers {name} (run={run}) {} bytes", part.len());
                bytes.extend(part);
            }
        }
        #[cfg(feature = "pdf")]
        lib.append_standard_prints(&mut bytes)?;
        let mut image = env!("YULANG_IMAGE_BUILD").as_bytes().to_vec();
        image.extend(Sha256::digest(&bytes));
        image.extend(bytes);
        Ok(image)
    }
}

const PLAIN: &str =
    "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::article::*";
const ARTICLE: &str =
    "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::article::*";
const PAPER: &str = "say 1\n...\nTest.";
const MATH: &str = "say 1\n...\nThe equation is $x=1$.";
