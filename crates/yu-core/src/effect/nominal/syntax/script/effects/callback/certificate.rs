//! Replay the actual handler projections with Yulang.RustVisibility.
//! Only numbers, lists and flags enter Lean. No user source is interpolated.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use crate::recursive::branch::handlers::observations::REPORT;
use std::collections::BTreeSet;

pub(super) fn window(w: &Window, caller: &Visibility, result: &Visibility) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        // Outside the union of all Only sets, all parents are indistinguishable.
        let mut parents = BTreeSet::new();
        let history: Vec<_> = std::iter::successors(Some(w), |w| w.previous.as_deref()).collect();
        for mask in history.iter().map(|w| &w.grant).chain(
            caller
                .frames
                .iter()
                .chain(&w.origin.frames)
                .chain(&result.frames)
                .map(|(_, m, _)| m),
        ) {
            if let Permission::Only(keys) = mask.as_ref() {
                parents.extend(keys.iter().copied());
            }
        }
        let other = (0..).find(|p| !parents.contains(p)).unwrap();
        parents.insert(other);
        for &(id, ref mask, ref installed) in &caller.frames {
            let Delimiter::Handler(h) = id else { continue };
            for &p in &parents {
                let origin = if w.origin.frames.iter().any(|(d, _, _)| *d == id) {
                    format!("(some {})", w.origin.admits(h, p))
                } else {
                    "none".into()
                };
                let hs: Vec<_> = history.iter().map(|w| (w.at, w.grant.allows(p))).collect();
                lines.insert(format!(
                    "checkWindow {origin} {} {:?} {installed:?} {hs:?} = {}",
                    mask.allows(p),
                    caller.scopes,
                    result.admits(h, p)
                ));
            }
        }
    });
}

pub(in super::super) fn shot(
    visible: &Visibility,
    id: usize,
    q: &Occurrence,
    parent: u64,
    owner: bool,
    hidden: bool,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let installed = visible.intervening(id).scopes;
        lines.insert(format!(
            "checkShot {} {owner} true {} {installed:?} {:?} = {hidden}",
            q.hidden.contains(&id),
            visible.admits(id, parent),
            q.protected
        ));
    });
}

#[test]
fn check_visibility_traces() {
    let prelude = Prelude::standard().unwrap();
    REPORT.with_borrow_mut(|r| *r = Some(BTreeSet::new()));
    for (body, expected) in [
        (
            r"our g h = catch (ask::get() + h 0):
    ask::get(), k -> k
    v -> \_ -> v
our user() =
    my k = g (\i -> ask::get() * 100)
    catch (k 1): ask::get(), k2 -> k2 5
say user()",
            "501",
        ),
        (
            r"our g h = catch (ask::get() + h 0 + ask::get()):
    ask::get(), k -> catch (k 1): ask::get(), k2 -> k2 1000
say (deep (g (\i -> ask::get() * 100)))",
            "1501",
        ),
        (
            r"our delay f x = f
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> 30
our read x = ask::get()
our hidden f = expose (delay f 1)
say (expose (delay read 1))
say (deep (hidden read))",
            "30\n5",
        ),
    ] {
        let src = format!(
            "act ask:\n    our get: () -> int\nour deep(x:[_] _) = catch x: ask::get(), k -> deep (k 5)\n{body}"
        );
        let mut out = Vec::new();
        prelude
            .compile_script(src.into())
            .unwrap()
            .run(&mut out, 512)
            .unwrap();
        assert_eq!(String::from_utf8(out).unwrap().trim(), expected);
    }
    // Optional additional compiler inputs. Do not run arbitrary user programs.
    if let Some(paths) = std::env::var_os("YULANG_VISIBILITY_INPUTS") {
        for source in std::env::split_paths(&paths) {
            let text = std::fs::read_to_string(&source).unwrap();
            prelude
                .compile_script(text.into())
                .unwrap_or_else(|e| panic!("{source:?}: {e:?}"));
        }
    }
    let lines = REPORT.with_borrow_mut(|r| r.take().unwrap());
    assert!(lines.iter().any(|line| line.starts_with("checkBlock")));
    for function in ["checkWindow", "checkShot"] {
        for expected in ["true", "false"] {
            assert!(
                lines
                    .iter()
                    .any(|line| line.starts_with(function) && line.ends_with(expected)),
                "{lines:#?}"
            );
        }
    }
    if let Some(path) = std::env::var_os("YULANG_VISIBILITY_REPORT") {
        let mut source = String::from("import Yulang.RustVisibility\nopen Yulang.RustVisibility\n");
        for line in lines {
            source.push_str(&format!("example : {line} := by decide\n"));
        }
        std::fs::write(path, source).unwrap();
    }
}
