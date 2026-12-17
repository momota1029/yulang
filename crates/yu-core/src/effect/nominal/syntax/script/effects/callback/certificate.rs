//! Replay the actual handler projections with Yulang.RustVisibility.
//! Only numbers, lists and flags enter Lean. No user source is interpolated.
use super::*;
mod grants;
mod plans;
use crate::effect::nominal::syntax::Prelude;
use crate::recursive::branch::handlers::observations::{REPORT, permission};
use std::collections::BTreeSet;

// Capture the complete operands *before* the filters in perform.
// Retain the actual parent even if no callback installation is selected.
pub(in super::super) fn send_inputs(
    effects: &Effects,
    visible: &Visibility,
    parent: u64,
) -> Option<Arc<str>> {
    REPORT.with_borrow(Option::is_some).then(|| {
        let mut offers = Vec::new();
        let mut slots = Vec::new();
        for (delimiter, grant, _) in &visible.frames {
            match delimiter {
                Delimiter::Handler(id) => offers.push(format!("({id}, {})", permission(grant))),
                Delimiter::Installation(id, slot) => {
                    slots.push(format!("({id}, {slot}, {})", permission(grant)));
                }
                Delimiter::Condition(..) | Delimiter::Exit(..) => {}
            }
        }
        let guards: Vec<_> = visible
            .guards
            .iter()
            .map(|(scope, grant)| format!("({scope}, {})", permission(grant)))
            .collect();
        let callers = effects.callers().collect::<Vec<_>>();
        format!(
            "⟨{parent}, {:?}, {callers:?}, [{}], [{}], [{}]⟩",
            effects.active,
            offers.join(", "),
            guards.join(", "),
            slots.join(", ")
        )
        .into()
    })
}

pub(super) fn window(w: &Window, caller: &Visibility, result: &Visibility) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        grants::window(lines, w, caller, result);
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

pub(super) fn select(window: &Window, caller: &Visibility, barriers: &[&Window]) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        grants::select(lines, window, caller, barriers);
        let history: Vec<_> = std::iter::successors(Some(window), |w| w.previous.as_deref())
            .map(|w| (w.at, matches!(*w.grant, Permission::Glob)))
            .collect();
        let ids: Vec<_> = barriers.iter().map(|w| w.at).collect();
        lines.insert(format!(
            "checkSelection {:?} {history:?} = {ids:?}",
            caller.scopes
        ));
    });
}

pub(super) fn pending(
    source: &Visibility,
    barriers: &[&Window],
    windows: &[&Window],
    mut after: Option<&Suspended>,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        grants::suspend(lines, source, barriers, after);
        let installed: Vec<_> =
            std::iter::successors(Some(source), |v| v.suspended.as_ref().map(|g| &g.outside))
                .flat_map(|v| v.frames.iter().map(|(_, _, at)| at))
                .collect();
        let ids: Vec<_> = barriers.iter().map(|w| w.at).collect();
        let mut pending = Vec::new();
        // A stage stores the offer just before crossing this boundary.
        // Compare the actual stored masks to the full preceding prefix.
        for i in (0..windows.len()).rev() {
            let stage = after.unwrap();
            pending.push(stage.barrier);
            let frames = &stage.outside.frames;
            assert_eq!(frames.len(), source.frames.len());
            for ((id, mask, at), (saved, actual, installed_at)) in source.frames.iter().zip(frames)
            {
                assert!(id == saved && at == installed_at);
                let mut parents = BTreeSet::new();
                for grant in windows[..i].iter().map(|w| &w.grant).chain([mask, actual]) {
                    if let Permission::Only(keys) = grant.as_ref() {
                        parents.extend(keys.iter().copied());
                    }
                }
                parents.insert((0..).find(|p| !parents.contains(p)).unwrap());
                for p in parents {
                    let prefix: Vec<_> = windows[..i]
                        .iter()
                        .map(|w| (w.at, w.grant.allows(p)))
                        .collect();
                    lines.insert(format!(
                        "checkWindow none {} {:?} {at:?} {prefix:?} = {}",
                        mask.allows(p),
                        source.scopes,
                        actual.allows(p)
                    ));
                }
            }
            after = stage.outside.suspended.as_deref();
        }
        assert_eq!(
            after.map(std::ptr::from_ref),
            source.suspended.as_deref().map(std::ptr::from_ref)
        );
        pending.reverse();
        lines.insert(format!(
            "Yulang.PendingBarriers.pending {installed:?} {ids:?} = {pending:?}"
        ));
    });
}

// Use one namespace per trace for all snapshots, on both sides of the
// equality. Different masks or installation sites get different payloads.
#[derive(Default)]
struct Names {
    ids: Vec<Delimiter>,
    payloads: Vec<(Mask, Arc<[usize]>)>,
}

fn intern<T: Eq>(names: &mut Vec<T>, x: T) -> usize {
    if let Some(i) = names.iter().position(|y| *y == x) {
        return i;
    }
    names.push(x);
    names.len() - 1
}

impl Names {
    fn frames(&mut self, v: &Visibility) -> Vec<(usize, usize)> {
        v.frames
            .iter()
            .map(|(d, m, s)| {
                (
                    intern(&mut self.ids, *d),
                    intern(&mut self.payloads, (m.clone(), s.clone())),
                )
            })
            .collect()
    }

    fn groups(&mut self, v: &Visibility) -> String {
        let history: Vec<_> =
            std::iter::successors(v.suspended.as_deref(), |g| g.outside.suspended.as_deref())
                .map(|g| ([g.barrier], self.frames(&g.outside)))
                .collect();
        format!("{history:?}")
    }
}

pub(super) fn restore(
    before: &Visibility,
    credits: &[Rc<Window>],
    after: &Visibility,
    rest: &[usize],
) {
    REPORT.with_borrow_mut(|report| {
        if let Some(lines) = report {
            grants::restore(lines, before, credits, after, rest);
            let mut names = Names::default();
            let ids: Vec<_> = credits.iter().map(|w| w.at).collect();
            lines.insert(format!(
                "Yulang.RestoredFrames.restore (α := Nat) Yulang.RestoredFrames.multisetPay {} {ids:?} {:?} = ({}, {rest:?}, {:?})",
                names.groups(before), names.frames(before), names.groups(after), names.frames(after)
            ));
        }
    });
}

pub(super) fn state(cb: &Callback) -> Option<(String, String)> {
    REPORT.with_borrow(|r| r.is_some().then(|| (read_state(cb), grants::state(cb))))
}

fn read_state(cb: &Callback) -> String {
    // The zero sentinel only retains value checks. The newest window
    // is at the head; the newest inverse crossing is at the vector end.
    let ws: Vec<_> = std::iter::successors(Some(&cb.window), |w| w.previous.as_deref())
        .map(|w| w.at)
        .filter(|&i| i != 0)
        .collect();
    let cs: Vec<_> = cb.credits.iter().rev().map(|w| w.at).collect();
    format!("⟨{ws:?}, {cs:?}⟩")
}

pub(super) fn transfer(
    before: Option<(String, String)>,
    barriers: &[&Window],
    inverse: &[&Window],
    passage: &Passage,
    cb: &Callback,
) {
    if let Some((before, raw)) = before {
        let ids: Vec<_> = barriers.iter().map(|w| w.at).collect();
        let cs: Vec<_> = inverse.iter().rev().map(|w| w.at).collect();
        let step = match passage {
            Passage::Argument => "incoming",
            Passage::Result => "outgoing",
        };
        REPORT.with_borrow_mut(|r| {
            let lines = r.as_mut().unwrap();
            grants::transfer(lines, &raw, barriers, inverse, passage, cb);
            lines.insert(format!(
                "{step} {ids:?} {cs:?} {before} = {}",
                read_state(cb)
            ));
        });
    }
}

#[test]
fn check_visibility_traces() {
    let prelude = Prelude::standard().unwrap();
    REPORT.with_borrow_mut(|r| *r = Some(Default::default()));
    for (body, expected) in [
        grants::REUSED,
        // An anonymous callback escapes the handler around the pending
        // arithmetic. Both shots must restore the same saved arrays.
        (
            r"my h (x:[ask] _)=catch x: ask::get(), k -> h (k 1 + 2)
our work f=h(ask::get() + f())
say (catch work (\() -> ask::get()): ask::get(), j -> j 6 + j 3)",
            "15",
        ),
        // Reinstalling the context at the next request reuses only
        // the leading pending descriptor, even for two different shots.
        (
            r"my h(x:[ask] _)=catch x:
    ask::get(), k -> h (k 1 * 3) + h (k 2 + 4)
say (h (ask::get()+ask::get()))",
            "64",
        ),
        // An interruption of the argument to k carries a separate
        // reply window. Each resumed copy gets its own new state.
        (
            r"act state:
    our get: () -> int
    our next_value: () -> int
my h(x:[state] _,n:int)=catch x:
    state::get(), k -> h(k (state::next_value()+n), n+1)
    state::next_value(), j -> h(j n,n+1) + h(j (n+1),n+2)
    v -> v*10+n
say (h(state::get(),2))",
            "119",
        ),
        // The derived carrier of x+x is named after the collapse.
        // Reading the first field must still return just the input x.
        (
            r"our f(n: int, x) = if n == 0: (x, x+x) else: g(n - 1, x)
our g(n: int, x) = if n == 0: (x, x+x) else: f(n - 1, x)
say (f(3, 1))",
            "(1, 2)",
        ),
        // The third callback reaches the first through another formal.
        // Its protections must not be collapsed to one direct edge.
        (
            r"our rotate(f: () -> [ask] int, g, h, x: [ask] _) = catch x:
    ask::get(), k -> rotate(g,h,f,k (f()))
our a () = 1
our b () = 2
our c () = 3
say (rotate(a,b,c,ask::get()*100+ask::get()*10+ask::get()))",
            "123",
        ),
        // g is hidden in this frame, but f was supplied to its caller.
        // Those two handlers share an owner in the generated code.
        (
            r"our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our z() = ask::get()
our go(n: int, f: () -> [ask] _, g) =
    if n == 0: 0 else: run(n, go(n - 1, g, f) + g())
say (run(9, go(2, z, z)))",
            "11",
        ),
        // The bare shot installs two handlers with the same code
        // address. A recursive callback crosses both activations.
        (
            r"our top(n: int, action: [ask] _) = catch action:
    ask::get(), k -> top(n, k n)
    v -> v
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> top(5, k n)
    v -> v
our z() = ask::get()
our go(n: int, f: () -> [ask] _, g) =
    if n == 0: f() else: run(n, ask::get() + go(n - 1, g, f))
say (top(9, go(2, z, z)))",
            "8",
        ),
        // Two different grants are lost on two edges. In particular,
        // selecting the newest denial for both parents would be wrong.
        (
            r"act log:
    our get: () -> int
our run(n: int, action: [ask,log] _) = catch action:
    ask::get(), k -> run(n, k n)
    log::get(), k -> run(n, k (n + 4))
    v -> v
our make offset x = ask::get() * 10 + log::get() + x + offset
our go(n: int, f: int -> [_] _, g: int -> [ask] _, h: int -> [log] _) =
    if n == 0: f 0 * 1000000 + g 0 * 1000 + h 0 else:
        if n == 2: go(n - 1, g, h, f) else: run(n, go(n - 1, g, h, f))
say (run(9, go(3, make 0, make 100, make 200)))",
            "37143297",
        ),
        (
            r"act num:
    our get: int -> int
our top(x: [num] _) = catch x:
    num::get v, k -> top (k 9)
    y -> y
our run(a: int, action: [num] _) = catch action:
    num::get x, k if a == 2 -> run(6, k 2)
    num::get x, k if x == 2 -> run(7, k 3)
    y -> y
our go(n: int) = if n == 0: num::get 0 else: run(n, go(n - 1) * 10 + num::get n)
say (top (go 2))",
            "293",
        ),
        // A failed guard tries the next clause in the same frame, then
        // exhausts every window and reaches the host writer.
        (
            r#"our relay (x:[out] _)=catch x:
    out::write s,k if s == "a" -> k ()
our main ()=relay {print "b";print "a";print "c"}
main ()"#,
            "bc",
        ),
        // The forward call registers a pending result. The call back
        // into make needs a fresh list center for its empty result.
        (
            r"our make x = { if false: later x else: (); [] }
our later x = { make x; () }
say (make 1)",
            "[]",
        ),
        // Both SCCs redirect aliases. Only the second one has an explicit
        // permission, so the first exercises the pure early return.
        (
            r"our left f = if true: f() else: right f
our right f = left f
our first (f: () -> [ask] _) = if true: f() else: second f
our second (f: () -> [ask] _) = first f
say (right (\() -> 7))
say (second (\() -> 8))",
            "7\n8",
        ),
        (
            r#"error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
our read_path(path:str): [path_err] str = fail (path_err::denied path)
our read_as_app(path:str): [app_err] str = read_path path
say (catch (read_as_app "x"): app_err::path e, _ -> 42)"#,
            "42",
        ),
        (
            r"our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> 30
our read i = ask::get()
our g (x: _ -> [_] _) = x expose
our h q = q g
our later q = q 0 expose
say (deep (h (\a -> a (\b -> b read))))
say (deep (later (\i -> \b -> b read)))",
            "5\n5",
        ),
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
        (
            r"our read i = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our hidden q = expose (q read)
say (deep (hidden (\x -> \i -> x i + ask::get())))
say (deep (hidden (\x -> x)))",
            "35\n30",
        ),
        (
            r"our read i = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our wrap q = \x -> q x
our hidden q = expose (q read)
our invoke (q: _ -> [ask] _) = q expose
our blocked q = q expose
say (deep (hidden (wrap (\x -> \i -> x i))))
say (deep (invoke (\x -> x read)))
say (deep (blocked (\x -> x read)))",
            "30\n30\n5",
        ),
        (
            r"our read i = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our wrap q = \x -> q (\j -> x j)
our h q = expose (q read)
our p q = h (wrap q)
say (deep (p (\x -> \i -> x i)))",
            "30",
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
    plans::check(&prelude);
    // Check that the built-in examples alone exercise the different
    // obligations now checked together, even when inputs are supplied.
    REPORT.with_borrow(|r| {
        r.as_ref().unwrap().require(&[
            "scalar read",
            "opposite grants at one boundary",
            "separate carrier",
            "origin read",
            "visible recursive caller",
            "dispatch hit",
            "dispatch end",
            "dispatch retry",
            "signed retry",
            "signed changed",
            "signed duplicate",
            "signed repaid",
            "signed coordinates",
            "dispatch mixed visits",
            "dispatch skipped active",
            "restore skipped",
            "restore repeated",
            "restore rebound",
            "transfer reuse",
            "transfer allocation",
            "transfer stamp",
            "grant chain",
            "indirect route",
            "pending result",
            "empty result",
            "registration",
            "interface",
            "callback",
            "value",
            "head",
            "called",
            "cut",
            "subtraction",
            "projection",
            "condensed",
            "idle condensation",
            "value sweep",
            "row sweep",
            "scc redirect",
            "scc retained edge",
            "return display",
            "question",
            "glob omission",
            "chain display",
            "direct priority",
            "consumer cut",
            "consumer fork",
            "strict default",
            "direct emission",
            "gated emission",
            "immediate and deferred",
            "origin plan",
            "relayed input",
            "plan cuts",
            "skipped plan",
            "concrete candidates",
            "removal test",
            "chain projection",
            "batch projection",
            "blocked plan",
            "surviving plan",
            "signed release",
            "key removal",
        ]);
    });
    // Use the path-aware entry from check --types-full. User-supplied
    // programs are compiled but never run. Count coverage before deduplication.
    if let Some(paths) = std::env::var_os("YULANG_VISIBILITY_INPUTS") {
        use std::fmt::Write;
        let mut coverage = String::new();
        let take = || REPORT.with_borrow_mut(|r| r.as_mut().unwrap().take_coverage());
        take();
        for source in std::env::split_paths(&paths) {
            let text = std::fs::read_to_string(&source).unwrap();
            prelude
                .inspect_at(text.into(), Some(&source))
                .unwrap_or_else(|e| panic!("{source:?}: {e:?}"));
            let marks = take().into_iter().collect::<Vec<_>>().join(",");
            writeln!(coverage, "{source:?}\t{marks}").unwrap();
        }
        if let Some(path) = std::env::var_os("YULANG_VISIBILITY_COVERAGE") {
            std::fs::write(path, coverage).unwrap();
        }
    }
    let lines = REPORT.with_borrow_mut(|r| r.take().unwrap()).finish();
    for name in [
        "Yulang.WindowPermissions.Recovery.suspend ",
        "Yulang.WindowPermissions.Recovery.check ",
        "Yulang.WindowPermissions.window ",
        "Yulang.WindowPermissions.barriers ",
        "Yulang.WindowPermissions.transfer true ",
        "Yulang.WindowPermissions.transfer false ",
        "Yulang.MeasuredRequest.checkAfter ",
        "Yulang.UnifiedInference.SequentialExecution.Windows.Bridge.checkVisits ",
        "Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt.check ",
        "Yulang.UnifiedInference.SccProjection.Kernel.check ",
        "Yulang.UnifiedInference.SccProjection.Measured.checkValues ",
        "Yulang.UnifiedInference.SccProjection.Measured.checkRows ",
        "Yulang.TransferAudit.check ",
        "Yulang.FormalRoutes.check ",
        "Yulang.ConsumerPlans.check ",
        "Yulang.ReceiverScope.check ",
        "Yulang.ReceiverScope.split ",
        "Yulang.ReceiverScope.defaults ",
        "Yulang.BypassSearch.check ",
        "Yulang.PlanBypass.check ",
        "Yulang.PlanReplay.check ",
        "Yulang.PlanDecision.checkGraph ",
        "Yulang.PlanDecision.checkChain ",
        "Yulang.PlanChain.check ",
        "Yulang.PlanAtom.check ",
        "Yulang.PlanSurvival.checkBoundary ",
        "Yulang.CallSite.check ",
        "Yulang.CallEmission.checkArgument ",
        "Yulang.GraphReplay.check ",
        "Yulang.ProjectedFlow.idle ",
        "Yulang.RowPropagation.check [(",
        "checkBlock",
        "Yulang.RestoredFrames.restore",
        "checkSelection",
        "Yulang.PendingBarriers.pending",
        "incoming",
        "outgoing",
    ] {
        assert!(
            lines.iter().any(|line| line.starts_with(name)),
            "missing {name} in {} observations",
            lines.len()
        );
    }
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
        let mut source = String::from(
            "import Yulang.StructuralReadReplay\nimport Yulang.SccMeasuredRead\nimport Yulang.SccKernel\nimport Yulang.TransferAudit\nimport Yulang.MeasuredRequest\nimport Yulang.PortProjection\nimport Yulang.GraphReplay\nimport Yulang.CallSite\nimport Yulang.FormalRoutes\nimport Yulang.PlanRelease\nimport Yulang.ConsumerPlans\nimport Yulang.ReceiverScope\nimport Yulang.BypassSearch\nimport Yulang.RestoredFrames\nimport Yulang.SignedCallback\nimport Yulang.PendingBarriers\nopen Yulang.RustVisibility Yulang.SignedCallback\n",
        );
        source.insert_str(
            0,
            "import Yulang.WindowRecovery\nimport Yulang.WindowScriptWitness\n",
        );
        for line in lines {
            // Kernel reduction avoids elaborating a second copy of large
            // Boolean checks. The window state itself has no DecidableEq.
            let proof = if line.ends_with(" = true") || line.ends_with(" = false") {
                "decide +kernel"
            } else {
                "rfl"
            };
            source.push_str(&format!("example : {line} := by {proof}\n"));
        }
        std::fs::write(path, source).unwrap();
    }
}
