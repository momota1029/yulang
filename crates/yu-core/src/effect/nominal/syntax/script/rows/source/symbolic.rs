//! SymbolicJudgement.compile_iff. A name in an expression denotes the
//! actual itself. Keep concrete producers, joins and observed result
//! boundaries, but no private formal ports for a substituted call.
use super::*;
use smallvec::SmallVec;

// Formal name, argument occurrence, symbolic value.
type Args = SmallVec<[(Id, Node, Id); 3]>;

struct Call {
    target: Option<usize>,
    head: Node,
    scheme: Arc<Scheme>,
    args: Args,
}

enum Term {
    Number(Base),
    Constant(Bound),
    Join([Id; 2]),
    Output(Bound, SmallVec<[Id; 2]>),
}

#[derive(Default)]
struct Body {
    // The first n indices denote the public parameters. The remaining
    // terms are in dependency order. Forwarding introduces no term.
    inputs: usize,
    terms: SmallVec<[Term; 3]>,
    calls: SmallVec<[Call; 1]>,
    sites: SmallVec<[(Id, Node); 4]>,
    guards: Vec<(Id, Bound, Option<Node>)>,
    guarded: opening::Values,
}

impl Scheme {
    fn substitution(&self, n: usize) -> Option<&matched::Relation> {
        if !self.arithmetic.is_empty()
            || !self.orders.is_empty()
            || !self.elements.is_empty()
            || self.result_requirements.is_some()
            || self.higher.is_some()
            || self.constructor_demands.is_some()
            || !self.error_lifts.is_empty()
            || self.live_variables
            || !self.pure_rows.is_empty()
            || !self.callback_sources.is_empty()
            || !self.fresh_callbacks.is_empty()
            || !self.scalar_bindings.is_empty()
            || self.stored.is_some()
            || self.captures.is_some()
            || !self.weak_names.is_empty()
            || self.value_record_presence.is_some()
            || !self.displays.is_empty()
            || self.forwarding.is_some()
            || self.saved.is_some()
            || self.has_origins
            || self.template.is_some()
        {
            return None;
        }
        let relation = self.program.relation(self, n)?;
        relation.substitution(n)?;
        Some(relation)
    }
}

// Reject a non-call or an unsupported actual before creating syntax
// cursors or allocating the substitution. Look through at most one
// pair of parentheses so a callback argument also fails here.
// The expression reader remains responsible for the full check.
fn argument_head(tail: &rowan::GreenNodeData) -> Option<&rowan::GreenNodeData> {
    if tail.kind() != K::MlArgument.into() && tail.kind() != K::ColonApplicationTail.into() {
        return None;
    }
    value_head(tail)
}

fn value_head(group: &rowan::GreenNodeData) -> Option<&rowan::GreenNodeData> {
    let value = group.children().find_map(|c| c.into_node())?;
    if value.kind() == K::OperatorChain.into() {
        value.children().find_map(|c| c.into_node())
    } else {
        Some(value)
    }
}

fn literal(head: &rowan::GreenNodeData) -> bool {
    let k = head.kind();
    k == K::IntegerLiteral.into() || k == K::FloatLiteral.into() || k == K::StringLiteral.into()
}

pub(super) fn closed_candidate(tail: &Node) -> bool {
    argument_head(&tail.green()).is_some_and(|head| {
        literal(head)
            || (head.kind() == K::IdentifierExpression.into()
                && matches!(
                    spellings(head).next(),
                    Some((K::Identifier, "true" | "false"))
                ))
    })
}

fn candidate(body: &Node) -> bool {
    let tree = body.green();
    let mut parts = tree.children().filter_map(|c| c.into_node()).peekable();
    let Some(head) = parts.next() else {
        return false;
    };
    if parts.peek().is_none() {
        return literal(head)
            || head.kind() == K::IdentifierExpression.into()
            || head.kind() == K::ParenthesizedExpression.into()
            || head.kind() == K::IfExpression.into();
    }
    head.kind() == K::IdentifierExpression.into()
        && parts.all(|p| {
            argument_head(p)
                .and_then(|h| {
                    if h.kind() == K::ParenthesizedExpression.into() {
                        value_head(h)
                    } else {
                        Some(h)
                    }
                })
                .is_some_and(|h| {
                    let k = h.kind();
                    k == K::IdentifierExpression.into()
                        || k == K::ParenthesizedExpression.into()
                        || k == K::IfExpression.into()
                        || literal(h)
                })
        })
}

struct Target<'a> {
    scheme: &'a Arc<Scheme>,
    relation: &'a matched::Relation,
    owner: Option<usize>,
}

impl Source<'_, '_> {
    fn substitution<'a>(&self, value: &'a Data, arity: usize) -> Option<Target<'a>> {
        let Data::Function(f) = value else {
            return None;
        };
        let scheme = f.inferred.get()?;
        let relation = scheme.substitution(arity)?;
        if self.d.stored.binding(value).is_some() || self.locals.contains_key(&Rc::as_ptr(f)) {
            return None;
        }
        Some(Target {
            scheme,
            relation,
            owner: self.schedule.ids.get(&Rc::as_ptr(f)).copied(),
        })
    }

    // The surrounding expression may be opaque, recursive or effectful.
    // Accept only a closed expression here. No local binding, effect row
    // or unresolved name can enter the substituted portion of the call.
    pub(super) fn closed_call(
        &mut self,
        value: &Data,
        head: &Node,
        parts: impl ExactSizeIterator<Item = Node>,
    ) -> Option<Id> {
        #[cfg(test)]
        if tests::OFF.get() {
            return None;
        }
        if self.marker.is_some() || self.d.selections.is_some() || self.g.source_closures_enabled()
        {
            return None;
        }
        let target = self.substitution(value, parts.len())?;
        let mut body = Body::default();
        let out = body.call(self, target, head.clone(), parts)?;
        #[cfg(test)]
        tests::CLOSED.set(tests::CLOSED.get() + body.calls.len());
        Some(body.publish(self, out))
    }
}

// Read a whole definition before allocating even its header. Only a
// successful judgement may publish sites, demands or dependencies.
pub(super) fn direct(
    d: &Driver<'_>,
    f: &Definition,
    schedule: &mut Schedule,
    g: &mut Graph,
) -> Option<Scheme> {
    let arity = f.params.len() + usize::from(f.receiver.is_some());
    if f.body.kind() != K::OperatorChain
        || f.scheme.is_some()
        || f.result.is_some()
        || f.recursive.get()
        || f.local_loop.is_some()
        || !f.clauses.is_empty()
        || !(1..128).contains(&arity)
        || d.selections.is_some()
        || g.has_casts()
        || !candidate(&f.body)
    {
        return None;
    }
    #[cfg(test)]
    if tests::OFF.get() || graph::source_probe::recording() {
        return None;
    }
    let mut params = LexicalPorts::new();
    // An unconditional universal method binds an unconstrained first
    // argument. Nominal receivers and inherited premises require the
    // ordinary header and its dictionary evidence.
    if let Some(r) = &f.receiver {
        if !r.owner.is_empty()
            || !r.inherited.is_empty()
            || d.attached.layouts.contains_key(&r.owner)
            || r.name == "_"
        {
            return None;
        }
        params.insert(&r.name, 0);
    }
    for p in &f.params {
        let i = params.len();
        let name = p.plain_binder()?;
        if name == "_" || params.insert(name, i).is_some() {
            return None;
        }
    }
    let mut s = Source {
        marker: None,
        d,
        params: &params,
        locals: &HashMap::new(),
        g,
        dots: &mut Vec::new(),
        position: f.position,
        in_arm: false,
        owner: schedule.ids[&std::ptr::from_ref(f)],
        schedule,
    };
    let mut body = Body {
        inputs: params.len(),
        ..Body::default()
    };
    let before = d.missed_slot.get();
    let result = body.expr(&s, &f.body);
    d.missed_slot.set(before);
    let out = result?;
    #[cfg(test)]
    {
        tests::COUNT.set(tests::COUNT.get() + body.calls.len());
        tests::DIRECT.set(tests::DIRECT.get() + 1);
    }
    Some(body.signature(&mut s, f, out))
}

impl Term {
    fn parts(&self) -> (Bound, &[Id]) {
        match self {
            Self::Number(b) => (Bound::scalar(*b), &[]),
            Self::Constant(b) => (*b, &[]),
            Self::Join(pair) => (Bound::NEVER, pair),
            Self::Output(b, args) => (*b, args),
        }
    }
}

impl Body {
    fn push(&mut self, term: Term) -> Id {
        let i = self.inputs + self.terms.len();
        self.terms.push(term);
        i
    }

    // Do not choose between competing diagnostic witnesses, or accept a
    // contradiction here. The ordinary path can locate the offending use.
    fn require(&mut self, i: Id, cap: Bound, source: Option<Node>) -> Option<()> {
        if i >= self.inputs {
            let b = match self.terms[i - self.inputs] {
                Term::Number(b) => Bound::scalar(b),
                Term::Constant(b) => b,
                _ => return None,
            };
            if b.join(cap) != cap {
                return None;
            }
        }
        if self.guarded.get(&i).is_some() {
            return None;
        }
        self.guarded.insert(i, self.guards.len());
        self.guards.push((i, cap, source));
        Some(())
    }

    fn expr(&mut self, s: &Source<'_, '_>, n: &Node) -> Option<Id> {
        // A failed attempt at an arbitrary inner call must not rewalk
        // the entire suffix of a nested application at every level.
        if self.inputs == 0
            && !matches!(
                n.kind(),
                K::IntegerLiteral | K::FloatLiteral | K::StringLiteral | K::IdentifierExpression
            )
        {
            if n.kind() != K::OperatorChain {
                return None;
            }
            let mut parts = n.children();
            let head = parts.next()?;
            if parts.next().is_some() || head.kind() == K::OperatorChain {
                return None;
            }
            let out = self.expr(s, &head)?;
            self.sites.push((out, n.clone()));
            return Some(out);
        }
        let out = match n.kind() {
            K::OperatorChain => {
                let mut parts = n.children().collect::<SmallVec<[_; 4]>>().into_iter();
                let head = parts.next()?;
                if parts.len() == 0 {
                    self.expr(s, &head)?
                } else {
                    self.apply(s, head, parts)?
                }
            }
            K::ParenthesizedExpression if !syntax::comma(n) => self.expr(s, &single(n).ok()?)?,
            K::IntegerLiteral => self.push(Term::Number(Base::Int)),
            K::FloatLiteral => self.push(Term::Number(Base::Float)),
            K::StringLiteral if !n.children().any(|p| p.kind() == K::StringInterpolation) => {
                self.push(Term::Constant(Bound::scalar(Base::Str)))
            }
            K::IdentifierExpression => match plain_identifier(n)? {
                "true" | "false" => self.push(Term::Constant(Bound::scalar(Base::Bool))),
                name if self.inputs != 0 => *s.params.get(name)?,
                _ => return None,
            },
            K::IfExpression => {
                let (values, fallback) = control::branches(n, |test, body| {
                    let t = self.expr(s, &test).ok_or_else(|| unsupported(n))?;
                    self.require(t, Bound::scalar(Base::Bool), Some(test))
                        .ok_or_else(|| unsupported(n))?;
                    self.expr(s, &body).ok_or_else(|| unsupported(n))
                })
                .ok()?;
                let mut out = self.expr(s, &fallback?)?;
                for v in values.rev() {
                    out = self.push(Term::Join([v, out]));
                }
                out
            }
            _ => return None,
        };
        self.sites.push((out, n.clone()));
        Some(out)
    }

    fn apply(
        &mut self,
        s: &Source<'_, '_>,
        head: Node,
        parts: impl ExactSizeIterator<Item = Node>,
    ) -> Option<Id> {
        if head.kind() != K::IdentifierExpression {
            return None;
        }
        let name = plain_identifier(&head)?;
        if matches!(name, "true" | "false")
            || s.params.contains_key(name)
            || s.d
                .link
                .is_some_and(|l| l.imports_reference(s.position, name, &head) != Ok(false))
            || s.d
                .local_constructor(s.position, name, &head)
                .ok()?
                .is_some()
        {
            return None;
        }
        let (value, key) = s.d.global_entry(s.position, name, &head).ok()??;
        if key.and_then(|k| s.d.stored.values.get(k)).is_some() {
            return None;
        }
        let target = s.substitution(value, parts.len())?;
        self.call(s, target, head, parts)
    }

    fn call(
        &mut self,
        s: &Source<'_, '_>,
        target: Target<'_>,
        head: Node,
        parts: impl ExactSizeIterator<Item = Node>,
    ) -> Option<Id> {
        let Target {
            scheme,
            relation,
            owner,
        } = target;
        let index = self.calls.len();
        self.calls.push(Call {
            target: owner,
            head,
            scheme: scheme.clone(),
            args: Args::new(),
        });
        for ((formal, cap), part) in relation.arguments().zip(parts) {
            if !matches!(part.kind(), K::MlArgument | K::ColonApplicationTail) {
                return None;
            }
            let node = single(&part).ok()?;
            let actual = self.expr(s, &node)?;
            if let Some(b) = cap {
                self.require(actual, b, None)?;
            }
            self.calls[index].args.push((formal, node, actual));
        }
        let (lower, cols) = relation.result();
        if lower.unit || lower.range {
            return None;
        }
        let mut args = cols.map(|j| self.calls[index].args[j].2);
        Some(match args.len() {
            0 => self.push(Term::Constant(lower)),
            // At an opaque use the consumer can inspect the initial
            // lower bound before solving (e.g. at a mixed branch).
            1 if lower == Bound::NEVER && self.inputs != 0 => args.next()?,
            _ => {
                let values = args.collect();
                self.push(Term::Output(lower, values))
            }
        })
    }

    // DirectSignature.project_iff + direct_iff. The output is the only
    // reachability query. A reverse sweep marks each predecessor once,
    // even if the same actual is returned along exponentially many paths.
    fn signature(self, s: &mut Source<'_, '_>, f: &Definition, out: Id) -> Scheme {
        let n = self.inputs;
        let size = n + self.terms.len();
        let mut live: SmallVec<[bool; 16]> = smallvec::smallvec![false; size];
        let mut lower = Bound::NEVER;
        let mut choice = false;
        live[out] = true;
        for (j, term) in self.terms.iter().enumerate().rev() {
            if !live[n + j] {
                continue;
            }
            let (base, sources) = term.parts();
            lower = lower.join(base);
            choice |= base == Bound::NEVER && sources.len() > 1;
            for &i in sources {
                live[i] = true;
            }
        }
        let mut ty = Ty::Output((0..n).filter(|&i| live[i]).collect(), lower);
        if choice {
            s.g.direct_mapper(f, s.params, &ty);
        }
        let mut demands = Vec::new();
        for (i, cap, node) in &self.guards {
            if *i < n
                && let Some(node) = node
                && let Some(site) = graph::DemandSite::new(s.d, node, OriginKind::Requirement, *cap)
            {
                demands.push((*i, site));
            }
        }
        let cap = |i: Id| self.guarded.get(&i).map(|&j| self.guards[j].1);
        let rows = Arc::new(ArrowRows::pure_application());
        for i in (0..n).rev() {
            ty = Ty::Arrow(Arc::new(Ty::Input(i, cap(i))), rows.clone(), Arc::new(ty));
        }
        for (i, node) in self.sites {
            s.g.representation_site(i, &node);
        }
        for call in self.calls {
            call.record(
                s,
                |i| i,
                |_, i, site| {
                    if i < n && site.matches_bound(cap(i)) {
                        demands.push((i, site.clone()));
                    }
                },
            );
        }
        demands.sort_unstable_by_key(|(i, _)| *i);
        let cache = s.g.direct_dispatch(size, |i| {
            if i < n {
                (Bound::NEVER, &[][..])
            } else {
                self.terms[i - n].parts()
            }
        });
        Scheme::scalar_function(ty, cache.bind(&f.body, s.params, &[]), demands.into())
    }

    // At an opaque use check_bounds visits producers in port order.
    // Reserve the intrinsic result before opening the literal actuals,
    // since either can fail the same outer demand.
    fn publish(self, s: &mut Source<'_, '_>, out: Id) -> Id {
        debug_assert_eq!(self.inputs, 0);
        debug_assert_eq!(out + 1, self.terms.len());
        let g = &mut *s.g;
        let result = match &self.terms[out] {
            Term::Constant(b) => g.literal(*b),
            Term::Output(b, sources) => Instance::start_output(g, *b, sources.len()),
            _ => unreachable!("a closed call always owns a result"),
        };
        let mut ids = SmallVec::<[Id; 4]>::with_capacity(self.terms.len());
        for term in &self.terms[..out] {
            ids.push(match term {
                Term::Number(b) => g.number(*b),
                Term::Constant(b) => g.literal(*b),
                _ => unreachable!("only literals enter a closed call"),
            });
        }
        if let Term::Output(lower, sources) = &self.terms[out] {
            for &i in sources {
                Instance::connect_output(g, result, ids[i], *lower, sources.len());
            }
        }
        for (i, node) in self.sites {
            g.expression_site(ids[i], &node);
        }
        for (i, cap, _) in self.guards {
            g.require(ids[i], cap);
        }
        for call in self.calls {
            call.record(
                s,
                |i| ids[i],
                |g, id, site| g.record_demand(id, site.clone()),
            );
        }
        result
    }
}

impl Call {
    fn record(
        self,
        s: &mut Source<'_, '_>,
        resolve: impl Fn(Id) -> Id,
        mut demand: impl FnMut(&mut Graph, Id, &graph::DemandSite),
    ) {
        let g = &mut *s.g;
        if let (Some(seen), Some(to)) = (&mut s.schedule.observed, self.target) {
            seen.push(to);
        }
        let mut values = opening::Values::default();
        for (key, n, i) in self.args {
            let id = resolve(i);
            values.insert(key, id);
            g.representation_site(id, &n);
        }
        // One pass over the original witnesses, regardless of
        // the number of constrained inputs.
        for (key, site) in &self.scheme.demands {
            if let Some(&id) = values.get(key) {
                demand(g, id, site);
            }
        }
        if let Some(plan) = &self.scheme.dispatch {
            g.bind_values(&self.head, None, plan, &values, None);
        }
    }
}

#[cfg(test)]
pub(super) fn set_eager(eager: bool) {
    tests::OFF.set(eager);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    thread_local! {
        pub(super) static DIRECT: Cell<usize> = const { Cell::new(0) };
        pub(super) static COUNT: Cell<usize> = const { Cell::new(0) };
        pub(super) static CLOSED: Cell<usize> = const { Cell::new(0) };
        pub(super) static OFF: Cell<bool> = const { Cell::new(false) };
    }

    #[test]
    fn guards_stay_with_the_argument() {
        let lib = Prelude::standard().unwrap();
        let pre = "our id x = x\nour choose b x y = if b: x else: y\nour first x y = x\n";
        for (rhs, use_site, valid, hits) in [
            ("first x (choose b x y)", "say: f 1 2 3", false, 2),
            ("first x (choose 1 x y)", "say: f true 2 3", false, 0),
            ("choose b (id x) (id y)", "say: f true 2 3", true, 3),
            ("id (if b: id x else: id y)", "say: f true 2 3", true, 3),
            ("first x (id y)", "say: f false true 2", true, 2),
            ("choose b x (id 1.5)", "say: f true 2 3", true, 2),
        ] {
            let source = format!("{pre}our f b x y = {rhs}\n{use_site}");
            COUNT.set(0);
            let result = lib.check_at(source.clone().into(), None, true);
            assert_eq!(result.is_ok(), valid, "{source}: {result:?}");
            assert!(
                if hits == 0 {
                    COUNT.get() == 0
                } else {
                    COUNT.get() >= hits
                },
                "{rhs}: {}",
                COUNT.get()
            );
            OFF.set(true);
            let eager = lib.check_at(source.into(), None, true);
            OFF.set(false);
            assert_eq!(format!("{result:?}"), format!("{eager:?}"), "{rhs}");
        }
    }

    #[test]
    fn intrinsic_result_is_checked_before_the_actual() {
        let lib = Prelude::standard().unwrap();
        for source in [
            "my f x = if x < 0: x else: builtin::int_mod x 7\nmy bad:bool = f 8\nsay: bad",
            "our f x = if true: 1 else: x\nsay: if f 1: 1 else: 2",
            "our f x = x\nsay: if f 1: 1 else: 2",
        ] {
            let actual = lib.check_at(source.into(), None, true).unwrap_err();
            OFF.set(true);
            let expected = lib.check_at(source.into(), None, true).unwrap_err();
            OFF.set(false);
            assert_eq!(format!("{actual:?}"), format!("{expected:?}"), "{source}");
        }
    }

    #[test]
    fn closed_boundary() {
        let lib = Prelude::standard().unwrap();
        CLOSED.set(0);
        lib.check_at(
            "our id x = x\nmy result = id 1\nsay: result".into(),
            None,
            true,
        )
        .unwrap();
        assert!(CLOSED.get() > 0);
    }

    #[test]
    fn universal_receiver_and_reordered_arguments_keep_their_own_demands() {
        let lib = Prelude::standard().unwrap();
        let defs = "our choose b x y = if b: x else: y
pub role Test 's:
    pub s.pick x b = choose b s x
    pub s.same = s
impl Test 's";
        let source =
            format!("{defs}\nsay: (2).pick 3 true\nsay: \"abc\".pick \"def\" false\nsay: (4).same");
        let run = || {
            let mut out = Vec::new();
            lib.compile_script(source.clone().into())
                .unwrap()
                .run(&mut out, 65536)
                .unwrap();
            out
        };
        DIRECT.set(0);
        let actual = run();
        assert!(DIRECT.get() >= 3, "{}", DIRECT.get());
        assert_eq!(actual, b"2\ndef\n4\n");
        OFF.set(true);
        assert_eq!(actual, run());
        let bad = format!("{defs}\nsay: (2).pick 3 4");
        let error = || lib.check_at(bad.clone().into(), None, true).unwrap_err();
        let expected = error();
        OFF.set(false);
        assert_eq!(format!("{:?}", error()), format!("{expected:?}"));
    }

    #[test]
    fn compose() {
        let lib = Prelude::standard().unwrap();
        DIRECT.set(0);
        let source = "our id x = x\nour choose b x y = if b: x else: y\nour f b x y = choose b (id x) (id y)\nsay: (f true 1 2, f false false true)";
        COUNT.set(0);
        lib.check_at(source.into(), None, true).unwrap();
        assert!(COUNT.get() >= 3, "{}", COUNT.get());
        assert!(DIRECT.get() >= 3, "{}", DIRECT.get());
    }
}
