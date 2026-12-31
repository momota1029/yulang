//! Scalar dispatch in closed standard functions. Restore the same ports
//! and declaration-relative occurrences as Graph::prepare_dispatch.
use super::*;
use crate::effect::nominal::syntax::operators::Infix;

type Span = (u32, u32);
type Operand = (&'static str, Span);

impl Bindings {
    pub(in super::super::super) fn primitive(
        body: Span,
        operands: &[Operand],
        domain: Base,
    ) -> Box<Self> {
        // The wrapper allocates its formals, result and arrows first.
        // Graph::primitive then allocates the result and the inputs
        // in reverse argument order. These wrappers consume the outer
        // arrow directly, so only the inner arrows need a value port.
        // The omitted port came last. Operand indices stay unchanged.
        let n = operands.len();
        let primitive = n + 1 + n;
        let ports = primitive + 1 + n + n.saturating_sub(1);
        let mut before = vec![None; ports];
        before[n] = Some(primitive);
        let mut sites = rustc_hash::FxHashMap::default();
        let (start, len) = body;
        sites.insert(Site(start.into(), len, K::OperatorChain), primitive);
        let mut inputs = Vec::with_capacity(n);
        for (i, &(name, (pos, len))) in operands.iter().enumerate() {
            let input = primitive + 1 + 2 * (n - 1 - i);
            before[input] = Some(i);
            inputs.push((name.to_owned(), i));
            sites.insert(Site(pos.into(), len, K::IdentifierExpression), i);
            sites.insert(Site(pos.into(), len, K::OperatorChain), input);
        }
        let edges: Vec<_> = before.iter().map(Option::as_slice).collect();
        // Only the float companion annotates trailing arguments. Its
        // receiver and both int parameters have only an upper bound.
        Self::closed(start, inputs, sites, &edges, domain == Base::Float, |i| {
            if i == primitive || (domain == Base::Float && (1..n).contains(&i)) {
                Flags::concrete(domain)
            } else {
                Flags::default()
            }
        })
    }

    pub(in super::super::super) fn integer_binary(
        (start, len): Span,
        operands: &[Operand; 2],
        op: Infix,
        negate: Option<(Span, Span)>,
        output: Base,
    ) -> Box<Self> {
        // Two formals, the result port and two arrow ports precede the
        // operator. Arithmetic and equality share a numeric join. Equality
        // returns a fresh bool, as does the optional negation of an order.
        const RESULT: Id = 2;
        const OP: Id = RESULT + 1 + 2;
        let last = OP + usize::from(op == Infix::Eq || negate.is_some());
        let mut before: [&[Id]; OP + 2] = [&[]; OP + 2];
        before[RESULT] = std::slice::from_ref(&last);
        if output == Base::Int || op == Infix::Eq {
            before[OP] = &[0, 1];
        }
        let mut sites = rustc_hash::FxHashMap::default();
        let mut inputs = Vec::with_capacity(operands.len());
        for (i, &(name, (pos, span))) in operands.iter().enumerate() {
            inputs.push((name.to_owned(), i));
            sites.insert(Site(pos.into(), span, K::IdentifierExpression), i);
        }
        sites.insert(Site(start.into(), len, K::OperatorChain), last);
        if let Some(((at, n), (inner, size))) = negate {
            sites.insert(Site(at.into(), n, K::ParenthesizedExpression), OP);
            sites.insert(Site(inner.into(), size, K::OperatorChain), OP);
        }
        Self::closed(start, inputs, sites, &before[..=last], false, |i| {
            if i == last || (i == OP && negate.is_some()) {
                Flags::concrete(output)
            } else {
                Flags::default()
            }
        })
    }

    fn closed(
        start: u32,
        inputs: Vec<(String, Id)>,
        sites: rustc_hash::FxHashMap<Site, Id>,
        before: &[&[Id]],
        has_wide: bool,
        bounds: impl Fn(Id) -> Flags,
    ) -> Box<Self> {
        let (offsets, edges) = crate::recursive::graph::transpose(before);
        let after = Successors { offsets, edges };
        let base = Table::propagate(&after, bounds);
        Box::new(Self {
            body: start.into(),
            inputs: inputs.into(),
            shared: None,
            cache: Arc::new(Cache {
                columns: symbolic::Columns::fresh(),
                after,
                base,
                has_wide,
                requests: None,
                sites,
                calls: Default::default(),
                #[cfg(test)]
                snapshot: None,
            }),
        })
    }

    #[cfg(test)]
    pub(in super::super::super) fn check_scalar(&self, other: &Self) {
        assert_eq!(self.body, other.body);
        let sorted = |b: &Self| {
            let mut xs = b.inputs.clone();
            xs.sort();
            xs
        };
        assert_eq!(sorted(self), sorted(other));
        assert!(self.shared.is_none() && other.shared.is_none());
        let a = &self.cache;
        let b = &other.cache;
        assert_eq!(a.after.offsets, b.after.offsets);
        assert_eq!(a.after.edges, b.after.edges);
        assert_eq!(a.base.0, b.base.0);
        assert_eq!(a.has_wide, b.has_wide);
        assert_eq!(a.sites, b.sites);
        assert!(a.calls.is_empty() && b.calls.is_empty());
        assert!(a.requests.is_none() && b.requests.is_none());
        assert_eq!(a.snapshot, b.snapshot);
    }
}
