//! A call such as (s.split ",").join "-" supplies its next receiver
//! through the result of the method, possibly after more arguments.
use super::*;

// Never pay for repeated full candidate solves on successively shorter
// suffixes of a failing chain.
#[derive(Default)]
pub(super) struct Attempt {
    tried: bool,
}

impl Attempt {
    // The ordinary wave has already selected the first method. Check the
    // entire remaining path before copying the graph. Keep the full solve,
    // including the original arguments, latent rows and result demands.
    pub(super) fn finish(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        first: (Id, &Scheme),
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
        let mut previous = first;
        let mut plan = smallvec::SmallVec::<[(&text::Interface, &Scheme); 4]>::new();
        for dot in dots {
            let Field::Name(name) = &dot.key else {
                return None;
            };
            if dot.index.is_some()
                || g.field_writes.contains(&dot.result)
                || schedule.frozen.contains_key(&dot.site)
                || competing(g, dot.value)
            {
                return None;
            }
            let owner = all.get(receiver(g, previous, dot.value)?)?;
            let method = owner.methods.get(name)?.as_deref()?;
            plan.push((owner, method));
            previous = (dot.result, method);
        }

        self.tried = true;
        #[cfg(test)]
        tests::ATTEMPTS.update(|n| n + 1);
        let mut candidate = g.snapshot();
        for (dot, &(_, method)) in dots.iter().zip(&plan) {
            candidate.enter_module(&dot.node);
            let f = method.instantiate(&mut candidate);
            dot.apply_method(&mut candidate, f);
        }
        // A scheme can itself add deferred projections. Leave these for
        // the ordinary resolver, including their priority over methods.
        if deferred(&candidate) || !finish_graph(&mut candidate, &[])? {
            return None;
        }
        for (dot, &(owner, _)) in dots.iter().zip(&plan) {
            if competing(&candidate, dot.value)
                || !std::ptr::eq(candidate.companion(dot.value, all)?, owner)
            {
                return None;
            }
        }
        #[cfg(test)]
        tests::LINKS.update(|n| n + dots.len());
        *g = candidate;
        Some(())
    }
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

// Follow only direct application results, never an input, a join or a
// scalar with a variable lower bound. The type strictly decreases even
// if the graph contains a cycle.
fn receiver(g: &Graph, (mut port, method): (Id, &Scheme), value: Id) -> Option<&'static str> {
    if method.template.is_some() {
        return None;
    }
    let Ty::Arrow(_, _, output) = &method.ty else {
        return None;
    };
    let mut ty = output.as_ref();
    while port != value {
        let Ty::Arrow(_, _, next) = ty else {
            return None;
        };
        port = g.arrow_output(port)?;
        ty = next;
    }
    match ty {
        Ty::List(_, _, _, ListHead::Known(..)) => Some(text::LIST),
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Str) => {
            Some(text::STRINGS)
        }
        Ty::Output(vars, b) if vars.is_empty() && *b == Bound::scalar(Base::Float) => {
            Some(text::FLOATS)
        }
        _ => None,
    }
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
}
