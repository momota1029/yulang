//! §6.3. Reopen scalar constraints at each use. A carrier can occur in
//! the result even when it has no name in the printed function type.
use super::*;
use arithmetic::Site;

#[derive(Serialize, Deserialize)]
pub(super) struct Operations {
    arithmetic: Vec<Demand>,
    orders: Vec<Comparison>,
}

#[derive(Serialize, Deserialize)]
struct Demand {
    op: Operator,
    carrier: Id,
    inputs: Vec<Id>,
    lower: Union,
    // Left and right operands can coincide or appear in reverse order.
    operands: Option<(Id, Id)>,
    sites: Vec<(u32, Option<usize>)>,
}

#[derive(Serialize, Deserialize)]
enum Operator {
    Add,
    Sub,
    Mul,
    Eq,
}

#[derive(Serialize, Deserialize)]
struct Comparison {
    inputs: [Box<[Id]>; 2],
    right_lower: Union,
}

impl Operations {
    pub(super) fn capture(s: &Scheme) -> Option<Self> {
        let mut arithmetic = Vec::with_capacity(s.arithmetic.len());
        for d in &s.arithmetic {
            let Requirement {
                op,
                carrier,
                inputs,
                lower,
                operands,
                sites,
                structures,
                output: None,
            } = d
            else {
                return None;
            };
            if !structures.is_empty() {
                return None;
            }
            let op = match op {
                Arithmetic::Add => Operator::Add,
                Arithmetic::Sub => Operator::Sub,
                Arithmetic::Mul => Operator::Mul,
                Arithmetic::Eq => Operator::Eq,
                // Div.out needs a separate binder and its own upper bound.
                Arithmetic::Div => return None,
            };
            let sites = sites
                .iter()
                .map(|site| match site {
                    Site::Operation(pos) => Some((*pos, None)),
                    Site::Call(pos, slot) => Some((*pos, Some(*slot))),
                    Site::Lexical(..) => None,
                })
                .collect::<Option<_>>()?;
            arithmetic.push(Demand {
                op,
                carrier: *carrier,
                inputs: inputs.clone(),
                lower: scalar(*lower)?,
                operands: *operands,
                sites,
            });
        }
        let mut orders = Vec::with_capacity(s.orders.len());
        for order in &s.orders {
            let Order {
                inputs,
                right_lower,
                methods: None,
            } = order
            else {
                return None;
            };
            orders.push(Comparison {
                inputs: inputs.clone(),
                right_lower: scalar(*right_lower)?,
            });
        }
        Some(Self { arithmetic, orders })
    }

    pub(super) fn install(self, scheme: &mut Scheme) -> Option<()> {
        for d in self.arithmetic {
            scheme.arithmetic.push(Requirement {
                operands: d.operands,
                sites: d
                    .sites
                    .into_iter()
                    .map(|(pos, slot)| match slot {
                        None => Site::Operation(pos),
                        Some(i) => Site::Call(pos, i),
                    })
                    .collect(),
                carrier: d.carrier,
                op: match d.op {
                    Operator::Add => Arithmetic::Add,
                    Operator::Sub => Arithmetic::Sub,
                    Operator::Mul => Arithmetic::Mul,
                    Operator::Eq => Arithmetic::Eq,
                },
                inputs: d.inputs,
                lower: bound(d.lower)?,
                structures: Vec::new(),
                output: None,
            });
        }
        for order in self.orders {
            scheme.orders.push(Order {
                inputs: order.inputs,
                right_lower: bound(order.right_lower)?,
                methods: None,
            });
        }
        Some(())
    }
}

impl Operations {
    // Boundary::scalar sorts and deduplicates these lists. Keep that
    // invariant for the binary searches performed by Requirement::derived
    // and by Instance::open on the result projection.
    pub(super) fn closed(
        &self,
        s: &Scalar,
        source: Option<&SourceFile>,
        targets: &Targets<'_>,
    ) -> bool {
        let formal = |i: Id| s.inputs.iter().any(|&(j, _)| i == j);
        let sorted = |xs: &[Id]| xs.windows(2).all(|w| w[0] < w[1]);
        let output = &s.output.0;
        if self.arithmetic.is_empty() && self.orders.is_empty() {
            return output.iter().copied().all(formal);
        }
        let Some(dispatch) = &s.dispatch else {
            return false;
        };
        if !sorted(output) || s.inputs.iter().any(|&(i, _)| !dispatch.has_port(i)) {
            return false;
        }
        // A carrier belongs to the current scheme. Forwarded operations
        // also need the ordinal of the original requirement in the callee.
        let mut carriers = smallvec::SmallVec::<[Id; 2]>::new();
        for d in &self.arithmetic {
            if !dispatch.has_port(d.carrier)
                || formal(d.carrier)
                || d.inputs.is_empty()
                || !sorted(&d.inputs)
                || !d.inputs.iter().copied().all(formal)
                || d.sites.is_empty()
                || d.sites.iter().any(|&(p, slot)| {
                    let valid = match slot {
                        None => dispatch.operation_site(p),
                        Some(i) => targets
                            .get(&p)
                            .is_some_and(|callee| i < callee.arithmetic.len()),
                    };
                    !valid
                        || source.is_some_and(|f| {
                            let i = p as usize;
                            i >= f.text().len() || !f.text().is_char_boundary(i)
                        })
                })
            {
                return false;
            }
            if let Some((a, b)) = d.operands
                && (d.lower != Union::NEVER
                    || d.inputs.len() > 2
                    || !d.inputs.contains(&a)
                    || !d.inputs.contains(&b))
            {
                return false;
            }
            carriers.push(d.carrier);
        }
        carriers.sort_unstable();
        let local = |&i: &Id| formal(i) || carriers.binary_search(&i).is_ok();
        sorted(&carriers)
            && output.iter().all(local)
            && self.orders.iter().all(|o| {
                !o.inputs[0].is_empty()
                    && (!o.inputs[1].is_empty() || o.right_lower != Union::NEVER)
                    && o.inputs.iter().all(|xs| sorted(xs) && xs.iter().all(local))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Store::public omits a primitive order until its domain is known.
    // Exercise the internal header consumed by the importer.
    fn original(body: &str) -> Arc<Scheme> {
        let lib = Prelude::standard().unwrap();
        let mut d = lib.driver().unwrap();
        lib.open_roles(&mut d, |_| false).unwrap();
        let source = lib.surface(format!("pub f {body}").into()).unwrap();
        let item = source.root.first_child().unwrap();
        let (_, value) = d.binding(&mut Env::at(Some(0)), &item, None).unwrap();
        let f = value.row_definition().unwrap();
        d.infer_linked_rows(std::slice::from_ref(f), None).unwrap();
        f.inferred.get().unwrap().clone()
    }

    fn save(body: &str) -> Scalar {
        Scalar::capture(&original(body), None).unwrap()
    }

    #[test]
    fn both_operand_orders_and_equality_survive_the_wire_format() {
        for body in ["x y=x<y", "x y=y>x", "x y=x==y"] {
            let scheme = original(body);
            assert!(!scheme.orders.is_empty() || !scheme.arithmetic.is_empty());
            let serialize = |s| postcard::to_stdvec(&Scalar::capture(s, None).unwrap()).unwrap();
            let bytes = serialize(&scheme);
            let wire: Scalar = postcard::from_bytes(&bytes).unwrap();
            let restored = wire.restore(None).unwrap();
            assert_eq!(serialize(&restored), bytes, "{body}");
            assert_eq!(
                format!("{:?}", scheme.orders),
                format!("{:?}", restored.orders)
            );
            assert_eq!(
                format!("{:?}", scheme.arithmetic),
                format!("{:?}", restored.arithmetic)
            );
        }
    }

    #[test]
    fn a_carrier_is_local_and_distinct_from_the_suppliers() {
        let add = || save("x y = x+y");
        let mut bad = add();
        let demand = &mut bad.operations.arithmetic[0];
        assert!(bad.output.0.contains(&demand.carrier));
        demand.carrier = bad.inputs[0].0;
        assert!(bad.restore(None).is_none());
        let mut bad = add();
        bad.operations.arithmetic[0].carrier = usize::MAX;
        assert!(bad.restore(None).is_none());
        let mut bad = add();
        bad.operations.arithmetic[0].inputs.reverse();
        assert!(bad.restore(None).is_none());
        let mut bad = add();
        bad.operations.arithmetic[0].operands = Some((usize::MAX, 0));
        assert!(bad.restore(None).is_none());
        let mut bad = add();
        bad.operations.arithmetic[0].sites[0].0 = u32::MAX;
        assert!(bad.restore(None).is_none());
    }

    #[test]
    fn comparisons_retain_both_operand_sources() {
        let order = || save("x y = x<y");
        let mut bad = order();
        bad.operations.orders[0].inputs[0] = Box::default();
        assert!(bad.restore(None).is_none());
        let mut bad = order();
        bad.operations.orders[0].inputs[1] = Box::new([usize::MAX]);
        assert!(bad.restore(None).is_none());
    }
}
