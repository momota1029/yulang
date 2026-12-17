//! Full permission operands, before projection onto one parent.
//! Repeated stamps remain distinct entries. Only the Lean side computes
//! the meet and checks the grants of the pairs actually cancelled.
use super::*;
use crate::recursive::branch::handlers::observations::Report;

fn grant(mask: &Permission) -> String {
    match mask {
        Permission::Glob => ".glob".to_owned(),
        Permission::Hidden => ".hidden".to_owned(),
        Permission::Only(ids) => format!(".only {ids:?}"),
    }
}

fn entries<'a>(windows: impl Iterator<Item = &'a Window>) -> String {
    let steps: Vec<_> = windows
        .map(|w| format!("({}, {})", w.at, grant(&w.grant)))
        .collect();
    format!("[{}]", steps.join(", "))
}

fn chain(w: &Window) -> impl Iterator<Item = &Window> {
    std::iter::successors(Some(w), |x| x.previous.as_deref())
}

fn frames(ids: &mut Vec<Delimiter>, v: &Visibility) -> String {
    let items: Vec<_> = v
        .frames
        .iter()
        .map(|(id, mask, scopes)| {
            let i = intern(ids, *id);
            format!("⟨{i}, {}, {scopes:?}⟩", grant(mask))
        })
        .collect();
    format!("[{}]", items.join(", "))
}

pub(super) fn window(lines: &mut Report, w: &Window, caller: &Visibility, result: &Visibility) {
    // Delimiters of different kinds can use the same numeric address.
    // Intern only the identity. Grants and installation scopes are raw data.
    let mut ids = Vec::new();
    let old = frames(&mut ids, &w.origin);
    let offered = frames(&mut ids, caller);
    let actual = frames(&mut ids, result);
    lines.insert(format!(
        "Yulang.WindowPermissions.window {old} {offered} {:?} {} = {actual}",
        caller.scopes,
        entries(chain(w))
    ));
}

pub(super) fn select(lines: &mut Report, w: &Window, caller: &Visibility, barriers: &[&Window]) {
    lines.insert(format!(
        "Yulang.WindowPermissions.barriers {:?} {} = {}",
        caller.scopes,
        entries(chain(w)),
        entries(barriers.iter().copied())
    ));
}

pub(super) fn state(cb: &Callback) -> String {
    let ws = entries(chain(&cb.window).filter(|w| {
        // An empty wrapper is neutral. Keep any non-neutral grant even
        // on a sentinel so a bad elision cannot disappear from the trace.
        w.at != 0 || !matches!(*w.grant, Permission::Glob)
    }));
    let cs = entries(cb.credits.iter().rev().map(Rc::as_ref));
    format!("⟨{ws}, {cs}⟩")
}

pub(super) fn transfer(
    lines: &mut Report,
    before: &str,
    barriers: &[&Window],
    inverse: &[&Window],
    passage: &Passage,
    cb: &Callback,
) {
    lines.cover(
        "opposite grants at one boundary",
        cb.credits.iter().any(|c| {
            chain(&cb.window).any(|w| {
                w.at == c.at && w.grant == c.grant && matches!(*w.grant, Permission::Only(_))
            })
        }),
    );
    let argument = matches!(passage, Passage::Argument);
    lines.insert(format!(
        "Yulang.WindowPermissions.transfer {argument} {} {} {before} = some {}",
        entries(barriers.iter().copied()),
        entries(inverse.iter().rev().copied()),
        state(cb)
    ));
}

// Calling q twice can leave the same stamp in the positive path and the
// inverse history. The original read reaches run for both operations.
// Each read introduced by q sees run for ask and outer for log.
pub(super) const REUSED: (&str, &str) = (
    r"act log:
    our get: () -> int
our run(x: [ask,log] _) = catch x:
    ask::get(), k -> run (k 1)
    log::get(), k -> run (k 2)
    v -> v
our outer(x: [ask,log] _) = catch x:
    ask::get(), k -> outer (k 8)
    log::get(), k -> outer (k 9)
    v -> v
our read i = 10 * ask::get() + log::get()
our expose (f: _ -> [_] _) = run (f 0)
our via (q: _ -> [ask] _) = expose (q (q read))
say (outer (via (\x -> x)))
say (outer (via (\x -> \i -> x i)))
say (outer (via (\x -> \i -> x i * 100 + read i)))",
    "12\n12\n121919",
);

fn stage_list(ids: &mut Vec<Delimiter>, first: Option<&Suspended>) -> String {
    let stages: Vec<_> = std::iter::successors(first, |g| g.outside.suspended.as_deref())
        .map(|g| {
            format!(
                "⟨({}, {}), {}⟩",
                g.barrier,
                grant(&g.grant),
                frames(ids, &g.outside),
            )
        })
        .collect();
    format!("[{}]", stages.join(", "))
}

pub(super) fn suspend(
    lines: &mut Report,
    source: &Visibility,
    barriers: &[&Window],
    after: Option<&Suspended>,
) {
    let mut ids = Vec::new();
    lines.insert(format!(
        "Yulang.WindowPermissions.Recovery.suspend {} {} {} = {}",
        stage_list(&mut ids, source.suspended.as_deref()),
        frames(&mut ids, source),
        entries(barriers.iter().copied()),
        stage_list(&mut ids, after),
    ));
}

pub(super) fn restore(
    lines: &mut Report,
    source: &Visibility,
    credits: &[Rc<Window>],
    after: &Visibility,
    rest: &[usize],
) {
    let mut ids = Vec::new();
    // Preserve the observed order. The residual credit vector in the
    // compiler contains identities only. Lean recovers its grants.
    lines.insert(format!(
        "Yulang.WindowPermissions.Recovery.check {} {} {} {} {rest:?} {} = true",
        stage_list(&mut ids, source.suspended.as_deref()),
        entries(credits.iter().rev().map(Rc::as_ref)),
        frames(&mut ids, source),
        stage_list(&mut ids, after.suspended.as_deref()),
        frames(&mut ids, after),
    ));
}
