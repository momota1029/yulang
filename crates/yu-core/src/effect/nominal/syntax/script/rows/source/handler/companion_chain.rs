//! ReceiverLayers.exact_run. Independent uses of selected results can
//! become ready together. Install each layer in the original site order.
use super::*;
use smallvec::SmallVec;

#[derive(Default)]
pub(super) struct Attempt {
    tried: bool,
}

impl Attempt {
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
            let &(key, rank) = outputs.get(&dot.value)?;
            let owner = all.get(key)?;
            let method = owner.methods.get(name)?.as_deref()?;
            if rank == layers.len() {
                layers.push(None);
            }
            steps.push(Step {
                owner,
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
                candidate.enter_module(&dot.node);
                let f = steps[i].method.instantiate(&mut candidate);
                dot.apply_method(&mut candidate, f);
                head = steps[i].next;
            }
        }
        // An opened scheme may itself add deferred projections. Keep
        // their priority, including errors, on the ordinary path.
        if deferred(&candidate) || !finish_graph(&mut candidate, &[])? {
            return None;
        }
        let mut facts = candidate.receiver_facts();
        for (dot, step) in dots.iter().zip(&steps) {
            if competing(&candidate, dot.value)
                || !std::ptr::eq(facts.companion(dot.value, all)?, step.owner)
            {
                return None;
            }
        }
        #[cfg(test)]
        tests::LINKS.update(|n| n + dots.len());
        drop(facts);
        *g = candidate;
        Some(())
    }
}

struct Step<'a> {
    owner: &'a text::Interface,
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
    g.is_top(i) || g.products.contains_key(&i) || g.declared_head(i).is_some() || g.is_arrow(i)
}

// Follow only direct applications. Each step strictly decreases the
// scheme even when the graph contains a cycle.
fn receiver(g: &Graph, mut port: Id, method: &Scheme) -> Option<(Id, &'static str)> {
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
        Ty::List(_, _, _, ListHead::Known(..)) => text::LIST,
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Str) => text::STRINGS,
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Float) => text::FLOATS,
        _ => return None,
    };
    Some((port, key))
}

#[cfg(test)]
mod tests {
    use super::*;
    thread_local! {
        pub(super) static DISABLE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        pub(super) static ATTEMPTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        pub(super) static LINKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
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
