//! Dispatch for a direct, saturated float primitive. Keep both the
//! identifier's formal port and the argument's required primitive port.
use super::super::super::floats::FloatMethod;
use super::*;

impl Bindings {
    pub(in super::super::super) fn float_method(method: &FloatMethod) -> Box<Self> {
        // The wrapper allocates its formals, result and arrows first.
        // Graph::primitive allocates the result, then pairs of input
        // and arrow ports in reverse argument order.
        let n = method.operands.len();
        let primitive = n + 1 + n;
        let ports = primitive + 1 + 2 * n;
        let mut before = vec![None; ports];
        before[n] = Some(primitive);
        let mut sites = rustc_hash::FxHashMap::default();
        let (start, len) = method.body;
        sites.insert(Site(start.into(), len, K::OperatorChain), primitive);
        let mut inputs = Vec::with_capacity(n);
        for (i, &(name, (pos, len))) in method.operands.iter().enumerate() {
            let input = primitive + 1 + 2 * (n - 1 - i);
            before[input] = Some(i);
            inputs.push((name.to_owned(), i));
            sites.insert(Site(pos.into(), len, K::IdentifierExpression), i);
            sites.insert(Site(pos.into(), len, K::OperatorChain), input);
        }
        let edges: Vec<_> = before.iter().map(Option::as_slice).collect();
        let (offsets, edges) = crate::recursive::graph::transpose(&edges);
        let after = Successors { offsets, edges };
        // The annotated argument and primitive output produce floats.
        // The receiver carries only an upper bound until application.
        let base = Table::propagate(&after, |i| {
            if i == primitive || (1..n).contains(&i) {
                Flags::concrete(Base::Float)
            } else {
                Flags::default()
            }
        });
        Box::new(Self {
            body: start.into(),
            inputs: inputs.into(),
            shared: None,
            cache: Arc::new(Cache {
                after,
                base,
                has_wide: true,
                requests: None,
                sites,
                calls: Default::default(),
                #[cfg(test)]
                snapshot: None,
            }),
        })
    }

    #[cfg(test)]
    pub(in super::super::super) fn check_float_method(&self, other: &Self) {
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
