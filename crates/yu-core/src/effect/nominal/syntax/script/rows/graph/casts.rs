//! §6.5. A conversion checks a source and produces a distinct result.
//! Only expected types introduce these boundaries, never ordinary flow.
//! A structural expectation opens one boundary per component. Function
//! inputs are the only positions with the opposite direction.
use super::*;
use product::Product;
use std::collections::BTreeMap;

// Expected types are finite, but their ports may share recursive nominals.
const DEPTH: usize = 32;

#[derive(Clone)]
pub(super) struct Boundaries {
    rules: Rc<Casts>,
    // Enums whose parameters occur only as direct payloads.
    enums: HashSet<usize>,
    // The declared shape of an input, whose own port is shared by every
    // use of the argument.
    written: HashMap<Id, Id>,
    // The two values that meet at a branch.
    branches: HashMap<Id, [Id; 2]>,
    pending: Vec<Pending>,
}

#[derive(Clone, Copy)]
struct Pending {
    value: Id,
    target: Id,
    side: Side,
}

/// Which end of the edge carries the written expectation.
#[derive(Clone, Copy)]
enum Side {
    /// A value enters an expected type.
    Result,
    /// An expected argument enters the domain of a supplied function.
    Input,
}

enum Domain {
    Scalar(Base),
    Struct(Head),
}

impl Graph {
    pub(in super::super) fn with_casts(d: &Driver<'_>) -> Self {
        Self {
            evidence: d.evidence.clone(),
            casts: (!d.casts.is_empty()).then(|| {
                Box::new(Boundaries {
                    rules: d.casts.clone(),
                    enums: d.types.enums().filter(|&i| d.covariant_enum(i)).collect(),
                    written: HashMap::new(),
                    branches: HashMap::new(),
                    pending: Vec::new(),
                })
            }),
            ..Self::with_outputs(&d.attached)
        }
    }

    fn ground_name(&self, id: Id, input: bool) -> Option<&str> {
        let written = if input { self.written(id) } else { id };
        if let Some((head, _)) = self.variants.get(&written) {
            return (head.layout.as_ref()?.arity == 0).then_some(&head.name);
        }
        // An opened input contributes only its upper bound. Reading a
        // previous argument's lower bound here would pick a cast by order.
        let b = if input {
            self.ports[id].upper?
        } else {
            self.receiver_bound(id)
        };
        let atom = b.scalars.sole_atom()?;
        (b == Bound::scalar(atom)).then_some(atom.name())
    }

    fn written(&self, id: Id) -> Id {
        let written = self.casts.as_ref().and_then(|c| c.written.get(&id));
        *written.unwrap_or(&id)
    }

    /// The port to connect to `target`. It is `value` itself when no
    /// rule can apply below the expected type.
    pub(in super::super) fn expected(&mut self, value: Id, target: Id) -> Id {
        if self.casts.is_none() || !self.convertible(target, DEPTH) {
            return value;
        }
        self.enter(value, target)
    }

    // Look only through positions with a direction. The element of a
    // list or of another recursive nominal type is invariant.
    fn convertible(&self, target: Id, depth: usize) -> bool {
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        if let Some(name) = self.expected_name(target) {
            let rules = &self.casts.as_ref().unwrap().rules;
            return rules.contains_key(name) || rules.values().any(|from| from.contains_key(name));
        }
        if let Some(a) = self.ports[target].arrow {
            return self.convertible(a.input, depth) || self.convertible(a.output, depth);
        }
        self.fields(target)
            .is_some_and(|xs| xs.values().any(|&x| self.convertible(x, depth)))
    }

    /// Name the shape required from an input before it is used.
    pub(in super::super) fn declared_input(&mut self, target: Id, shape: Id) {
        let shape = self.written(shape);
        if let Some(casts) = &mut self.casts {
            casts.written.insert(target, shape);
        }
    }

    pub(super) fn branches(&mut self, out: Id, sources: [Id; 2]) {
        if let Some(casts) = &mut self.casts {
            casts.branches.insert(out, sources);
        }
    }

    fn fields(&self, target: Id) -> Option<Product<Id>> {
        let casts = self.casts.as_ref()?;
        let id = match self.variants.get(&target) {
            Some((head, item)) => match head.owner {
                Nominal::Enum(i) if casts.enums.contains(&i) => {
                    return Some(Product::from([(Field::Index(0), *item)]));
                }
                Nominal::MultiEnum(i) if casts.enums.contains(&i) => *item,
                Nominal::Projected(_) if covariant(head) => *item,
                _ => return None,
            },
            None => self.written(target),
        };
        self.products
            .get(&id)
            .map(|xs| (**xs).clone())
            .filter(|xs| !xs.is_empty())
    }

    fn expected_name(&self, id: Id) -> Option<&str> {
        self.ground_name(id, true)
            .or_else(|| self.ground_name(id, false))
    }

    fn enter(&mut self, value: Id, target: Id) -> Id {
        if let Some(to) = self.ground_name(target, true) {
            if !self.casts.as_ref().unwrap().rules.contains_key(to) {
                return value;
            }
            let Some(from) = self
                .ground_name(value, false)
                .filter(|_| !self.joined(value))
            else {
                self.delay(value, target, Side::Result);
                return target;
            };
            return if let Some(domain) = self.direct_cast(value, from, to) {
                self.check_domain(value, domain);
                target
            } else {
                value
            };
        }
        if !self.convertible(target, DEPTH) {
            return value;
        }
        if let Some(a) = self.ports[target].arrow {
            let known = self.ports[value].arrow.map(|a| a.input);
            let input = self.leave(a.input, known);
            let output = self.port();
            let domain = self.arrow(input, output, a.latent);
            self.flow(value, domain);
            let checked = self.enter(output, a.output);
            self.flow(checked, a.output);
            return self.arrow(a.input, a.output, a.latent);
        }
        let Some(fields) = self.fields(target) else {
            return value;
        };
        // Demanding the parts of the join would equate its branches first.
        if let Some(&[left, right]) = self.casts.as_ref().unwrap().branches.get(&value) {
            let left = self.enter(left, target);
            self.flow(left, target);
            return self.enter(right, target);
        }
        let parts = fields.keys().map(|k| (k.clone(), self.port())).collect();
        let domain = self.product_like(target, &parts, false);
        self.flow(value, domain);
        for (key, &to) in &fields {
            let checked = self.enter(parts[key], to);
            self.flow(checked, to);
        }
        self.product_like(target, &fields, true)
    }

    // The domain to demand from a supplied function. Its known input is
    // a type, not another incoming value, so nothing flows from it.
    fn leave(&mut self, target: Id, known: Option<Id>) -> Id {
        if !self.convertible(target, DEPTH) {
            return target;
        }
        if self.expected_name(target).is_some() {
            let Some(known) = known else {
                let input = self.port();
                self.delay(input, target, Side::Input);
                return input;
            };
            return self.supplied(target, known, None).unwrap_or(target);
        }
        if let Some(a) = self.ports[target].arrow {
            let known = known.and_then(|id| self.ports[id].arrow);
            let input = self.port();
            let checked = self.enter(input, a.input);
            self.flow(checked, a.input);
            let output = self.leave(a.output, known.map(|a| a.output));
            return self.arrow(input, output, a.latent);
        }
        let Some(fields) = self.fields(target) else {
            return target;
        };
        let known = known.and_then(|id| self.fields(id));
        let parts = fields
            .iter()
            .map(|(k, &x)| {
                let known = known.as_ref().and_then(|xs| xs.get(k).copied());
                (k.clone(), self.leave(x, known))
            })
            .collect();
        self.product_like(target, &parts, true)
    }

    fn product_like(&mut self, target: Id, fields: &Product<Id>, provided: bool) -> Id {
        if let Some((head, _)) = self.variants.get(&target)
            && matches!(head.owner, Nominal::Enum(_))
        {
            let head = head.clone();
            return self.variant(head, fields[&Field::Index(0)], provided);
        }
        let id = self.port();
        self.product(id, fields.clone(), provided);
        if let Some(optional) = self.optional.get(&self.written(target)).cloned() {
            self.optional.insert(id, optional);
        }
        match self.variants.get(&target) {
            Some((head, _)) => {
                let head = head.clone();
                self.variant(head, id, provided)
            }
            None => id,
        }
    }

    // A type written by the domain of a function, as a fresh source.
    fn supplied(&mut self, from: Id, to: Id, evidence: Option<&Self>) -> Option<Id> {
        let known = evidence.unwrap_or(self);
        let name = known.ground_name(to, true)?;
        let from = self.expected_name(from)?;
        if !self.rule(from, name) {
            return None;
        }
        let head = known
            .variants
            .get(&known.written(to))
            .map(|(head, _)| head.clone());
        Some(match (Base::from_name(name), head) {
            (Some(atom), _) => {
                let id = self.port();
                self.supply(id, Bound::scalar(atom));
                id
            }
            (None, Some(head)) => {
                let args = self.port();
                self.product(args, Product::new(), true);
                self.variant(head, args, true)
            }
            (None, None) => return None,
        })
    }

    fn delay(&mut self, value: Id, target: Id, side: Side) {
        self.casts.as_mut().unwrap().pending.push(Pending {
            value,
            target,
            side,
        });
    }

    fn rule(&self, from: &str, to: &str) -> bool {
        let scalar = Base::from_name(from);
        !(from == to
            || scalar
                .zip(Base::from_name(to))
                .is_some_and(|(x, y)| x.below(y))
            || !self
                .casts
                .as_ref()
                .and_then(|c| c.rules.get(to))
                .is_some_and(|rules| rules.contains_key(from)))
    }

    fn direct_cast(&self, value: Id, from: &str, to: &str) -> Option<Domain> {
        if !self.rule(from, to) {
            return None;
        }
        Some(match Base::from_name(from) {
            Some(atom) => Domain::Scalar(atom),
            None => Domain::Struct(self.variants.get(&value)?.0.clone()),
        })
    }

    fn check_domain(&mut self, value: Id, domain: Domain) {
        match domain {
            Domain::Scalar(atom) => self.require(value, Bound::scalar(atom)),
            Domain::Struct(head) => {
                let args = self.port();
                self.product(args, Product::new(), false);
                let domain = self.variant(head, args, false);
                self.flow(value, domain);
            }
        }
    }

    // Solve the producers independently of their consuming boundaries.
    // A single snapshot serves all delayed sites, including nested calls.
    pub(super) fn resolve_casts(&mut self) {
        let pending = std::mem::take(&mut self.casts.as_mut().unwrap().pending);
        if pending.is_empty() {
            return;
        }
        let mut evidence = self.snapshot();
        if evidence.solve_constraints(None) != Some(true) {
            for p in pending {
                self.connect(p);
            }
            return;
        }
        let mut open = HashSet::new();
        evidence.mark_interface(
            evidence
                .members
                .iter()
                .chain(&evidence.projections)
                .copied(),
            |i, pos| {
                if !pos && !evidence.ports[i].annotated && evidence.leaf(i) {
                    open.insert(i);
                }
            },
        );
        open.extend(evidence.operators.iter().map(|&(_, out, _)| out));
        open.extend(evidence.elements.iter().map(|&(_, _, out)| out));
        open.extend(evidence.rigid.iter().map(|&(id, _)| id));
        for p in pending {
            let Pending {
                value,
                target,
                side,
            } = p;
            match side {
                Side::Input => {
                    if let Some(input) = self.supplied(target, value, Some(&evidence)) {
                        self.flow(input, value);
                        continue;
                    }
                }
                // Every member has its own conversion or is already in the
                // target. The runtime tag selects one of them.
                Side::Result
                    if !evidence.has_open_source(value, &open)
                        && let Some(refused) = evidence.each_member(value, target, self) =>
                {
                    for &from in &refused {
                        self.flow(from, target);
                    }
                    continue;
                }
                Side::Result => {
                    if let (Some(from), Some(to)) = (
                        evidence.ground_name(value, false),
                        self.ground_name(target, true),
                    ) && let Some(domain) = evidence.direct_cast(value, from, to)
                        && !evidence.has_open_source(value, &open)
                    {
                        self.check_domain(value, domain);
                        continue;
                    }
                }
            }
            self.connect(p);
        }
    }

    // An alternative is not an ordinary edge until the defaults settle.
    fn joined(&self, value: Id) -> bool {
        self.product_bounds.contains_key(&value)
            || self
                .defaults
                .iter()
                .any(|d| alternative(d) && d.to == value)
    }

    // §6.5. Treat the members of a union on their own and return those the
    // target refuses. None for a single source, which keeps the check of
    // its whole domain, and for a union no rule applies to.
    fn each_member(&self, value: Id, target: Id, targets: &Self) -> Option<Vec<Id>> {
        let to = targets.ground_name(target, true)?;
        let members = self.members(value)?;
        if members.len() < 2 || !members.keys().any(|from| self.rule(from, to)) {
            return None;
        }
        let included = |from: &str| {
            from == to
                || Base::from_name(from)
                    .zip(Base::from_name(to))
                    .is_some_and(|(x, y)| x.below(y))
        };
        // Scalars share one register without a tag, so two of them cannot
        // select different conversions.
        let scalar = |from: &str| Base::from_name(from).is_some();
        let tagged = members.keys().filter(|from| scalar(from)).count() < 2;
        members
            .iter()
            .filter(|&(from, _)| {
                !included(from) && !(self.rule(from, to) && (tagged || !scalar(from)))
            })
            // A source found only by the evidence has no port to report.
            .map(|(_, &id)| (id < targets.ports.len()).then_some(id))
            .collect()
    }

    // The name of every source and a port that supplies it. None when one of them has no name.
    fn members(&self, value: Id) -> Option<BTreeMap<&str, Id>> {
        let mut names = BTreeMap::new();
        let mut seen = HashSet::from([value]);
        let mut work = vec![value];
        while let Some(id) = work.pop() {
            let lower = self.ports[id].lower;
            for atom in lower.scalars.atoms() {
                names.entry(atom.name()).or_insert(id);
            }
            if lower.unit || lower.range {
                return None;
            }
            if !self.leaf(id) {
                names.entry(self.ground_name(id, false)?).or_insert(id);
            }
            let bounds = self.product_bounds.get(&id).into_iter().flatten();
            let defaults = self
                .defaults
                .iter()
                .filter(|d| alternative(d) && d.to == id)
                .map(|d| &d.from);
            for &from in self.ports[id].before.iter().chain(bounds).chain(defaults) {
                if seen.insert(from) {
                    work.push(from);
                }
            }
        }
        Some(names)
    }

    fn connect(&mut self, p: Pending) {
        match p.side {
            Side::Result => self.flow(p.value, p.target),
            Side::Input => self.flow(p.target, p.value),
        }
    }

    fn has_open_source(&self, value: Id, open: &HashSet<Id>) -> bool {
        let mut found = false;
        if !open.is_empty() {
            visit(
                value,
                |i| &self.ports[i].before,
                |i| found |= open.contains(&i),
            );
        }
        found
    }
}

fn alternative(link: &defaults::Choice<Id>) -> bool {
    !link.thunk && link.missing.is_none()
}

// §6.5. A finite nominal argument converts in one step. Recursive and
// collection arguments keep one invariant center instead.
pub(super) fn covariant(head: &Head) -> bool {
    head.layout.as_ref().is_some_and(|layout| {
        !layout.recursive
            && !layout.arrows
            && (0..layout.arity).all(|i| {
                !layout.invariant_parameter(i) && !layout.stores_input(i) && !layout.in_list(i)
            })
    })
}
