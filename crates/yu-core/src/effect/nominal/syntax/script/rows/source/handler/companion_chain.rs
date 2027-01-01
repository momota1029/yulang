//! ReceiverLayers.exact_run. Independent uses of selected results can
//! become ready together. Install each layer in the original site order.
use super::*;
use graph::Receiver;
use smallvec::SmallVec;

#[derive(Default)]
pub(super) struct Attempt {
    projected: bool,
    tried: bool,
}

pub(super) enum Progress {
    Applied,
    Solved,
}

impl Attempt {
    // Before making a decision copy, simplify the input graph to
    // lower joins and the sites which still observe each output.
    pub(super) fn start(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        dots: &[Dot],
        schedule: &Schedule,
        locals: &HashMap<*const Definition, Id>,
    ) -> Option<Progress> {
        #[cfg(test)]
        if tests::DISABLE.get() {
            return None;
        }
        if self.projected || self.tried || !d.casts.is_empty() || deferred(g) || dots.is_empty() {
            return None;
        }
        // Even a failed projection can visit the entire input graph.
        // Later waves may still use finish on direct method results.
        self.projected = true;
        // Reject mixed field/index waves before indexing their value edges.
        let mut names = SmallVec::<[&str; 4]>::new();
        for dot in dots {
            let name = dot.read_name(g, schedule)?;
            if let Some(owner) = g.declared_owner(dot.value) {
                if d.methods.get(owner, name).is_none()
                    || d.shapes.get(owner)?.types.contains_key(name)
                {
                    return None;
                }
            } else if d.methods.named(name).next().is_none()
                && !d.interfaces.as_ref().is_some_and(|all| {
                    [text::STRINGS, text::FLOATS, text::LIST]
                        .into_iter()
                        .any(|key| {
                            all.loaded(key)
                                .is_some_and(|m| m.methods.contains_key(name))
                        })
                })
            {
                return None;
            }
            names.push(name);
        }
        let mut view = graph::ReceiverSites::project(g, dots.iter().map(|d| (d.value, d.result)))?;
        let mut ready: SmallVec<[usize; 4]> = (0..dots.len())
            .filter(|&i| view.owner(i).is_some())
            .collect();
        let mut next = SmallVec::<[usize; 4]>::new();
        let mut steps = SmallVec::<[(usize, Step<'_>); 4]>::new();
        let mut rank = 0;
        while !ready.is_empty() {
            for i in ready.drain(..) {
                let dot = &dots[i];
                let name = names[i];
                if rank != 0 && can_select_early(d, dot, name) {
                    return None;
                }
                let owner = view.owner(i)?;
                let method = lookup(d, schedule, locals, dot, name, &owner)?;
                steps.push((
                    i,
                    Step {
                        owner,
                        method,
                        rank,
                        next: None,
                    },
                ));
                if steps.len() < dots.len()
                    && let Some((port, key)) = receiver(g, dot.result, method)
                {
                    view.supply(port, key, |s| next.push(s))?;
                }
            }
            next.sort_unstable();
            std::mem::swap(&mut ready, &mut next);
            rank += 1;
        }
        if steps.len() != dots.len() {
            return None;
        }
        self.tried = true;
        #[cfg(test)]
        tests::ATTEMPTS.update(|n| n + 1);
        // Here the probe would only copy pending leaf edges into before.
        // All selections are independent of the method argument edges.
        if rank == 1 && g.trivial_infix_probe() {
            #[cfg(test)]
            {
                let mut solved = g.decision_probe();
                assert_eq!(solved.solve(), Some(true));
                let mut facts = solved.receiver_facts();
                for (i, step) in &steps {
                    assert!(confirmed(d, &mut facts, &dots[*i], &step.owner));
                }
            }
            for (i, step) in &steps {
                apply(g, &dots[*i], step.method);
            }
            #[cfg(test)]
            tests::EARLY.update(|n| n + steps.len());
            return Some(Progress::Applied);
        }
        let mut candidate = g.snapshot();
        for (i, step) in &steps {
            apply(&mut candidate, &dots[*i], step.method);
        }
        let ordered = steps.iter().map(|(i, step)| (&dots[*i], &step.owner));
        validate(&mut candidate, d, ordered)?;
        #[cfg(test)]
        {
            // Check the projection against the independent decision solve
            // at each layer before accepting the completed plan.
            let mut cold = g.clone();
            for layer in steps.chunk_by(|a, b| a.1.rank == b.1.rank) {
                let mut solved = cold.decision_probe();
                assert_eq!(solved.solve(), Some(true));
                let mut facts = solved.receiver_facts();
                for (i, step) in layer {
                    assert!(
                        confirmed(d, &mut facts, &dots[*i], &step.owner),
                        "{:?}",
                        dots[*i].node
                    );
                    apply(&mut cold, &dots[*i], step.method);
                }
            }
            tests::EARLY.update(|n| n + steps.len());
            tests::LINKS.update(|n| n + steps.len());
        }
        *g = candidate;
        Some(Progress::Solved)
    }

    pub(super) fn finish(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        roots: &[(Id, &Scheme)],
        dots: &[Dot],
        schedule: &Schedule,
    ) -> Option<()> {
        #[cfg(test)]
        if tests::DISABLE.get() {
            return None;
        }
        if self.tried || !d.casts.is_empty() || deferred(g) {
            return None;
        }
        let all = d.interfaces.as_ref()?;
        let mut outputs = graph::PortMap::default();
        let mut steps = SmallVec::<[Step; 4]>::new();
        let mut layers = SmallVec::<[Option<usize>; 8]>::new();
        // A port must have a unique direct producer. A terminal result
        // needs no output certificate of its own.
        for &(id, scheme) in roots {
            if let Some((port, key)) = receiver(g, id, scheme)
                && outputs.insert(port, (key, 0usize)).is_some()
            {
                return None;
            }
        }
        for dot in dots {
            let name = dot.read_name(g, schedule)?;
            if competing(g, dot.value) {
                return None;
            }
            let &(Receiver::Library(key), rank) = outputs.get(&dot.value)? else {
                return None;
            };
            if rank != 0 && can_select_early(d, dot, name) {
                return None;
            }
            let owner = all.get(key)?;
            let method = owner.methods.get(name)?.as_deref()?;
            if rank == layers.len() {
                layers.push(None);
            }
            steps.push(Step {
                owner: Receiver::Library(key),
                method,
                rank,
                next: None,
            });
            if let Some((port, key)) = receiver(g, dot.result, method)
                && outputs.insert(port, (key, rank + 1)).is_some()
            {
                return None;
            }
        }
        // Link backwards so siblings are read forwards, even when the
        // traversal visited one entire path before the next one.
        for (i, step) in steps.iter_mut().enumerate().rev() {
            step.next = layers[step.rank].replace(i);
        }
        self.tried = true;
        #[cfg(test)]
        tests::ATTEMPTS.update(|n| n + 1);
        let mut candidate = g.snapshot();
        for mut head in layers {
            while let Some(i) = head {
                let dot = &dots[i];
                apply(&mut candidate, dot, steps[i].method);
                head = steps[i].next;
            }
        }
        validate(
            &mut candidate,
            d,
            dots.iter()
                .zip(&steps)
                .map(|(dot, step)| (dot, &step.owner)),
        )?;
        #[cfg(test)]
        tests::LINKS.update(|n| n + dots.len());
        *g = candidate;
        Some(())
    }
}

// A receiver still unknown in an earlier round can select a role or
// effect there, before the predicted result is available.
fn can_select_early(d: &Driver<'_>, dot: &Dot, name: &str) -> bool {
    matches!(
        name,
        "get" | "run" | "update" | "throw" | "debug" | "show" | "say"
    ) || d.attached.has(name, &dot.node)
        || d.attached.index_method(name, &dot.node)
        || d.attached.arithmetic(name, &dot.node).is_some()
        || d.attached.fold_method(name, &dot.node)
        || d.fold_default(name, &dot.node).is_some()
        || d.open_method(name, &dot.node).is_some()
        || d.effects.catalog.has_method_at(name, &dot.node)
}

// Planning is read-only. A discarded plan must not load modules or
// register dependencies with the declaration scheduler.
fn lookup<'a>(
    d: &'a Driver<'_>,
    schedule: &Schedule,
    locals: &HashMap<*const Definition, Id>,
    dot: &Dot,
    name: &str,
    owner: &Receiver,
) -> Option<&'a Scheme> {
    Some(match owner {
        Receiver::Library(key) => d
            .interfaces
            .as_ref()?
            .loaded(key)?
            .methods
            .get(name)?
            .as_deref()?,
        Receiver::Declared(key) => {
            let f = d.methods.get(key, name)?;
            let ptr = Rc::as_ptr(f);
            if !f.visible_at(&dot.node, &d.attached.bands)
                || d.shapes.get(key.as_ref())?.types.contains_key(name)
                || d.sleeping.contains_key(&ptr)
                || locals.contains_key(&ptr)
                || (schedule.observed.is_some() && schedule.ids.contains_key(&ptr))
            {
                return None;
            }
            f.inferred.get()?.as_ref()
        }
    })
}

fn apply(g: &mut Graph, dot: &Dot, method: &Scheme) {
    g.enter_module(&dot.node);
    let target = method.receiver_target(g);
    dot.apply_method(g, target);
}

fn validate<'d>(
    candidate: &mut Graph,
    d: &Driver<'_>,
    selected: impl Iterator<Item = (&'d Dot, &'d Receiver)>,
) -> Option<()> {
    if deferred(candidate) || !finish_graph(candidate, &[])? {
        return None;
    }
    let mut facts = candidate.receiver_facts();
    for (dot, owner) in selected {
        if !confirmed(d, &mut facts, dot, owner) {
            return None;
        }
    }
    Some(())
}

fn confirmed(
    d: &Driver<'_>,
    facts: &mut graph::ReceiverFacts<'_>,
    dot: &Dot,
    owner: &Receiver,
) -> bool {
    let id = dot.value;
    let g = facts.graph();
    match owner {
        Receiver::Library(key) => {
            // Match companion_with without loading a different module
            // when the finished graph refutes a provisional selection.
            if competing(g, id) {
                return false;
            }
            if g.list_center(id).is_some() {
                return *key == text::LIST;
            }
            match *key {
                text::STRINGS => facts.bound(id) == Bound::scalar(Base::Str),
                text::FLOATS => facts.bound(id) == Bound::scalar(Base::Float),
                _ => false,
            }
        }
        Receiver::Declared(key) => {
            let Field::Name(name) = &dot.key else {
                return false;
            };
            !g.has_product(id)
                && !g.is_top(id)
                && !g.is_arrow(id)
                && !g.is_reference(id)
                && g.declared_owner(id) == Some(key.as_ref())
                && fields::Declared::read(d, g, dot, name).is_none()
        }
    }
}

struct Step<'a> {
    owner: Receiver,
    method: &'a Scheme,
    rank: usize,
    next: Option<usize>,
}

fn deferred(g: &Graph) -> bool {
    !g.pending_reads.is_empty()
        || !g.positions.is_empty()
        || !g.pending_infix.is_empty()
        || !g.pending_calls.is_empty()
}

fn competing(g: &Graph, i: Id) -> bool {
    g.is_top(i) || g.has_product(i) || g.declared_head(i).is_some() || g.is_arrow(i)
}

// Follow only direct applications. Each step strictly decreases the
// scheme even when the graph contains a cycle.
fn receiver(g: &Graph, mut port: Id, method: &Scheme) -> Option<(Id, Receiver)> {
    if method.template.is_some() {
        return None;
    }
    let Ty::Arrow(_, _, output) = &method.ty else {
        return None;
    };
    let mut ty = output.as_ref();
    while let Ty::Arrow(_, _, next) = ty {
        port = g.arrow_output(port)?;
        ty = next;
    }
    let key = match ty {
        Ty::Packed(block) => return Some((port, Receiver::Declared(block.head().name.clone()))),
        Ty::Enum(head, _) if head.layout.is_some() => {
            return Some((port, Receiver::Declared(head.name.clone())));
        }
        Ty::List(_, _, _, ListHead::Known(..)) => text::LIST,
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Str) => text::STRINGS,
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Float) => text::FLOATS,
        _ => return None,
    };
    Some((port, Receiver::Library(key)))
}

#[cfg(test)]
mod tests {
    use super::*;
    thread_local! {
        pub(super) static DISABLE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        pub(super) static ATTEMPTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        pub(super) static EARLY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        pub(super) static LINKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    #[test]
    fn the_selected_body_must_not_hide_a_role_on_an_earlier_open_receiver() {
        let lib = Prelude::standard().unwrap();
        let src = r#"role Size 'a:
    our a.len: int
impl Size str:
    our a.len = 91
my f (s:str) = s.trim.len
say: f " a ""#;
        let run = |disabled| {
            DISABLE.set(disabled);
            let (script, types) = lib.inspect_script(src.into()).unwrap();
            let mut out = Vec::new();
            script.run(&mut out, 64).unwrap();
            (types, out)
        };
        assert_eq!(run(true), run(false));
    }

    #[test]
    fn an_already_checked_named_result_reaches_independent_uses() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct box {v:int} with:
    our x.stay = box {v:x.v + 1}
    our x.pick = x.v
my id x = x
my f () =
    my x = id (box {v:2}).stay
    (x.pick, (id x).pick, id true)
say: f()"#;
        let run = |disabled| {
            DISABLE.set(disabled);
            EARLY.take();
            let (script, types) = lib.inspect_script(src.into()).unwrap();
            let mut out = Vec::new();
            script.run(&mut out, 64).unwrap();
            (types, out)
        };
        let expected = run(true);
        assert_eq!(run(false), expected);
        assert_eq!(expected.1, b"(3, 3, true)\n");
        assert!(EARLY.take() >= 3);
    }

    #[test]
    fn an_independent_use_can_also_require_the_returned_nominal() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct box {v:int} with:
    our x.stay = box {v:x.v + 1}
    our x.pick = x.v
my need (x:box) = 0
my f () =
    my x = (box {v:2}).stay
    (need x, x.pick, (box {v:7}).pick)
say: f()"#;
        let run = |disabled| {
            DISABLE.set(disabled);
            let (script, types) = lib.inspect_script(src.into()).unwrap();
            let mut out = Vec::new();
            script.run(&mut out, 64).unwrap();
            (types, out)
        };
        let expected = run(true);
        assert_eq!(run(false), expected);
        assert_eq!(expected.1, b"(0, 3, 7)\n");
    }

    #[test]
    fn a_reopened_identity_forwards_the_site_of_a_later_method() {
        let lib = Prelude::standard().unwrap();
        let src = r#"my id x = x
my f (s:str) = (id (id (s.trim))).len
say: (f " a ", id true)"#;
        let run = |disabled| {
            DISABLE.set(disabled);
            EARLY.take();
            let (script, types) = lib.inspect_script(src.into()).unwrap();
            let mut output = Vec::new();
            script.run(&mut output, 64).unwrap();
            (types, output)
        };
        let expected = run(true);
        let actual = run(false);
        assert_eq!(actual, expected);
        assert_eq!(actual.1, b"(1, true)\n");
        assert!(EARLY.take() >= 2);
    }

    #[test]
    fn direct_method_results_share_one_final_solve() {
        let lib = Prelude::standard().unwrap();
        for n in [2, 8] {
            let mut expr = String::from("s");
            for _ in 0..n {
                expr = format!(r#"(({expr}.split ",").join ",")"#);
            }
            let source = format!("my f (s:str) = {expr}\nsay: f \"a,b\"");
            DISABLE.set(true);
            let (_, expected) = lib.inspect_script(source.clone().into()).unwrap();
            DISABLE.set(false);
            LINKS.take();
            let (script, types) = lib.inspect_script(source.into()).unwrap();
            assert_eq!(expected, types);
            assert!(LINKS.take() >= 2 * n - 1);
            let mut bytes = Vec::new();
            script.run(&mut bytes, 128).unwrap();
            assert_eq!(bytes, b"a,b\n");
        }
    }

    #[test]
    fn zero_argument_calls_keep_method_and_field_priority() {
        let lib = Prelude::standard().unwrap();
        let source = r#"my twice (x:float) = x.sqrt.sqrt
my clean (s:str) = s.trim.trim
my g t = t.trim.trim
say: (twice 16.0,clean " a ",g {trim:{trim:7,},})"#;
        let run = |disabled| {
            DISABLE.set(disabled);
            LINKS.take();
            let (script, types) = lib.inspect_script(source.into()).unwrap();
            let mut bytes = Vec::new();
            script.run(&mut bytes, 128).unwrap();
            (types, bytes)
        };
        let ordinary = run(true);
        assert_eq!(ordinary, run(false));
        assert_eq!(ordinary.1, b"(2.0, a, 7)\n");
        assert!(LINKS.take() >= 2);
    }

    #[test]
    fn a_late_failure_reverts_once_with_the_ordinary_diagnostic() {
        let lib = Prelude::standard().unwrap();
        let bad = r#"my f (s:str) = ((((s.split ",").join " ").split " ").join 1)
say: f "a,b""#;
        DISABLE.set(true);
        let ordinary = lib.inspect_script(bad.into()).err().unwrap();
        DISABLE.set(false);
        ATTEMPTS.take();
        LINKS.take();
        let error = lib.inspect_script(bad.into()).err().unwrap();
        assert_eq!(error, ordinary);
        assert_eq!(LINKS.take(), 0);
        assert_eq!(ATTEMPTS.take(), 1);
    }

    #[test]
    fn independently_supplied_receivers_keep_the_whole_wave() {
        let lib = Prelude::standard().unwrap();
        let run = |source: &str, disabled| {
            DISABLE.set(disabled);
            LINKS.take();
            ATTEMPTS.take();
            let (script, types) = lib.inspect_script(source.into())?;
            let mut bytes = Vec::new();
            script.run(&mut bytes, 128).unwrap();
            Ok::<_, Diagnostic>((types, bytes))
        };
        for width in [2, 5, 33] {
            let trim = ".trim".repeat(width);
            let source = format!(
                r#"my f (s:str) (x:float) = (s{trim}.len,x.sqrt.sqrt,((s.split ",").join "-"){trim})
say: f " a,b " 16.0"#
            );
            let expected = run(&source, true).unwrap();
            let actual = run(&source, false).unwrap();
            assert_eq!(actual, expected);
            assert_eq!(actual.1, b"(3, 2.0, a-b)\n");
            assert_eq!(ATTEMPTS.take(), 1);
            assert!(LINKS.take() >= 2 * width + 2);
        }
    }

    #[test]
    fn a_failure_in_another_path_does_not_commit_earlier_layers() {
        let lib = Prelude::standard().unwrap();
        let source = r#"my f (s:str) = (s.trim.trim.len, ((s.split ",").join "-").split 1)
say: f " a,b ""#;
        let issue = |disabled| {
            DISABLE.set(disabled);
            ATTEMPTS.take();
            LINKS.take();
            lib.inspect_script(source.into()).err().unwrap()
        };
        assert_eq!(issue(true), issue(false));
        assert_eq!(ATTEMPTS.take(), 1);
        assert_eq!(LINKS.take(), 0);
    }
}
