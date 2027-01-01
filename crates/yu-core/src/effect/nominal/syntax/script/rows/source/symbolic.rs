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
    Join(Id, Id),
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
    parts
        .next()
        .is_some_and(|h| h.kind() == K::IdentifierExpression.into())
        && parts.peek().is_some()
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

    pub(super) fn symbolic_body(&mut self, f: &Definition, result: Id) -> Option<Id> {
        if f.body.kind() != K::OperatorChain
            || !candidate(&f.body)
            || self.d.selections.is_some()
            || f.scheme.is_some()
            || f.result.is_some()
            || f.recursive.get()
            || f.receiver.is_some()
            || f.params.is_empty()
            || f.params.len() != self.params.len()
            || result != self.params.len()
            || self.g.next_port() != 2 * result + 1
            || self.g.has_casts()
            || self.params.values().any(|&i| i >= result)
            || !f.params.iter().all(|p| p.plain_binder().is_some())
        {
            return None;
        }
        #[cfg(test)]
        if tests::OFF.get() {
            return None;
        }
        let mut body = Body {
            inputs: result,
            ..Body::default()
        };
        let out = body.expr(self, &f.body)?;
        #[cfg(test)]
        tests::COUNT.set(tests::COUNT.get() + body.calls.len());
        Some(body.publish(self, out))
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
                    out = self.push(Term::Join(v, out));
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
            1 if lower == Bound::NEVER && self.inputs != 0 => {
                let arg = args.next()?;
                // join_values distinguishes an already known scalar
                // from an unknown on entry, even before propagation.
                let concrete = arg >= self.inputs
                    && match &self.terms[arg - self.inputs] {
                        Term::Constant(b) | Term::Output(b, _) => *b != Bound::NEVER,
                        Term::Number(_) => true,
                        Term::Join(..) => false,
                    };
                if concrete {
                    self.push(Term::Output(lower, smallvec::smallvec![arg]))
                } else {
                    arg
                }
            }
            _ => {
                let values = args.collect();
                self.push(Term::Output(lower, values))
            }
        })
    }

    fn publish(self, s: &mut Source<'_, '_>, out: Id) -> Id {
        let mut ids = SmallVec::<[Id; 4]>::with_capacity(self.terms.len());
        let resolve = |i: Id, ids: &[Id]| {
            if i < self.inputs {
                i
            } else {
                ids[i - self.inputs]
            }
        };
        let g = &mut *s.g;
        // check_bounds visits producers in port order. At a call in
        // an arbitrary context its intrinsic result can fail the same
        // demand as a literal argument. Keep the result first, exactly
        // as in the ordinary opening. A whole body has no outer demand.
        let boundary = (self.inputs == 0).then(|| match &self.terms[out] {
            Term::Constant(b) => g.literal(*b),
            Term::Output(b, sources) => Instance::start_output(g, *b, sources.len()),
            _ => unreachable!("a closed call always owns a result"),
        });
        for term in self.terms {
            let reserved = boundary.filter(|_| ids.len() == out);
            let i = match term {
                Term::Number(b) => g.number(b),
                Term::Constant(b) => reserved.unwrap_or_else(|| g.literal(b)),
                Term::Join(a, b) => g.join_branch_values(resolve(a, &ids), resolve(b, &ids)),
                Term::Output(lower, sources) => {
                    let n = sources.len();
                    let id = reserved.unwrap_or_else(|| Instance::start_output(g, lower, n));
                    for p in sources {
                        Instance::connect_output(g, id, resolve(p, &ids), lower, n);
                    }
                    id
                }
            };
            ids.push(i);
        }
        for (i, node) in self.sites {
            g.expression_site(resolve(i, &ids), &node);
        }
        for (i, cap, origin) in self.guards {
            let id = resolve(i, &ids);
            if let Some(n) = origin {
                g.demand_site(s.d, id, cap, &n, OriginKind::Requirement);
            }
            g.require(id, cap);
        }
        for call in self.calls {
            if let (Some(seen), Some(to)) = (&mut s.schedule.observed, call.target) {
                seen.push(to);
            }
            let mut values = opening::Values::default();
            for (key, n, i) in call.args {
                let id = resolve(i, &ids);
                values.insert(key, id);
                g.representation_site(id, &n);
            }
            // One pass over the original witnesses, regardless of
            // the number of constrained inputs.
            for (key, site) in &call.scheme.demands {
                if let Some(&id) = values.get(key) {
                    g.record_demand(id, site.clone());
                }
            }
            if let Some(plan) = &call.scheme.dispatch {
                g.bind_values(&call.head, None, plan, &values, None);
            }
        }
        resolve(out, &ids)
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
    fn compose() {
        let lib = Prelude::standard().unwrap();
        let source = "our id x = x\nour choose b x y = if b: x else: y\nour f b x y = choose b (id x) (id y)\nsay: (f true 1 2, f false false true)";
        COUNT.set(0);
        lib.check_at(source.into(), None, true).unwrap();
        assert!(COUNT.get() >= 3, "{}", COUNT.get());
    }
}
