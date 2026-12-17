//! Compare each regular opening of a directly selected field with a
//! renamed copy of the original interface. Even the unobserved requests
//! must have a target. Value and row ports use disjoint tags.
use super::*;
use crate::effect::nominal::syntax::script::product as syntax;
use std::collections::BTreeMap;

struct Demand {
    role: u64,
    member: usize,
    rows: Vec<usize>,
    ports: Vec<usize>,
}

impl Demand {
    fn read(
        role: &attached::Signature,
        member: &attached::MemberSite,
        input: Id,
        key: Id,
        item: Id,
        rows: &[(usize, Id)],
    ) -> Self {
        let mut ports = vec![2 * input, 2 * key, 2 * item];
        ports.extend(rows.iter().map(|(_, r)| 2 * r + 1));
        Self {
            role: role.id,
            member: member.range.start,
            rows: rows.iter().map(|(label, _)| *label).collect(),
            ports,
        }
    }

    fn term(&self) -> String {
        format!(
            "⟨({}, {}, {:?}), {:?}⟩",
            self.role, self.member, self.rows, self.ports
        )
    }
}

impl Graph {
    // Read the sources of every result leaf from the freshly opened graph.
    // At this point edges are queued and no caller constraint has been added.
    // Combined with the arrow's input and actual latent row, this enumerates
    // all data dependencies a client can observe through the selected field.
    fn observe_result(&self, old: &Ty, fresh: Id, before: &mut Vec<Id>, after: &mut Vec<Id>) {
        match old {
            Ty::Output(ids, lower) => {
                assert_eq!(*lower, self.ports[fresh].lower);
                before.extend(ids.iter().map(|i| 2 * i));
                if *lower == Bound::NEVER {
                    after.extend(
                        self.pending
                            .iter()
                            .filter(|(_, j)| *j == fresh)
                            .map(|(i, _)| 2 * i),
                    );
                } else {
                    after.extend(
                        self.defaults
                            .iter()
                            .filter(|d| d.to == fresh)
                            .map(|d| 2 * d.from),
                    );
                }
            }
            Ty::Product(children, _) => {
                assert_eq!(self.products[&fresh].len(), children.len());
                for (key, child) in children {
                    self.observe_result(child, self.products[&fresh][key], before, after);
                }
            }
            _ => unreachable!(),
        }
    }

    pub(in crate::effect::nominal::syntax::script::rows) fn record_projection(
        &self,
        scheme: &Scheme,
        site: &Node,
        first: usize,
        root: Id,
        out: &mut String,
    ) {
        let selected = site.next_sibling().unwrap();
        let field = syntax::index(&selected)
            .map_or_else(|| Field::Name(identifier(&selected).unwrap()), Field::Index);
        let Ty::Product(fields, _) = &scheme.ty else {
            unreachable!()
        };
        let Ty::Arrow(input, row, output) = &fields[&field] else {
            unreachable!()
        };
        let Ty::Input(source, _) = **input else {
            unreachable!()
        };
        let focus = scheme
            .elements
            .iter()
            .position(|d| d.inputs == [source])
            .unwrap();
        let original: Vec<_> = scheme
            .elements
            .iter()
            .map(|d| {
                let k = d.key.as_ref().unwrap();
                Demand::read(
                    k.declaration.as_ref().unwrap(),
                    k.member.as_ref().unwrap(),
                    d.inputs[0],
                    k.vars[0],
                    d.item,
                    &k.rows,
                )
            })
            .collect();
        let actual: Vec<_> = self.elements[first..]
            .iter()
            .map(|(i, k, j)| {
                let k = k.as_ref().unwrap();
                Demand::read(
                    k.declaration.as_ref().unwrap(),
                    k.member.as_ref().unwrap(),
                    *i,
                    k.port,
                    *j,
                    &k.rows,
                )
            })
            .collect();
        let arm = self.products[&root][&field];
        let current = self.ports[arm].arrow.unwrap();
        let mut old_public = vec![2 * source];
        let mut new_public = vec![2 * current.input];
        self.observe_result(output, current.output, &mut old_public, &mut new_public);
        old_public.extend(row.result.iter().map(|atom| match atom {
            Atom::Return(i, ..) => 2 * i + 1,
            _ => unreachable!(),
        }));
        new_public.extend(self.rows[current.latent].iter().map(|i| 2 * i + 1));
        assert_eq!(original.len(), actual.len());
        let mut forward = BTreeMap::new();
        let mut backward = BTreeMap::new();
        for (src, target) in original.iter().zip(&actual) {
            forward.extend(src.ports.iter().copied().zip(target.ports.iter().copied()));
            backward.extend(
                target
                    .ports
                    .iter()
                    .copied()
                    .zip(original[focus].ports.iter().copied()),
            );
        }
        let maps = format!(
            "{:?} {:?}",
            forward.into_iter().collect::<Vec<_>>(),
            backward.into_iter().collect::<Vec<_>>()
        );
        let system = |demands: &[Demand], dependencies: &[usize]| {
            let mut names = demands[focus].ports.clone();
            names.extend_from_slice(dependencies);
            let atoms = demands
                .iter()
                .map(Demand::term)
                .collect::<Vec<_>>()
                .join(", ");
            format!("⟨{names:?}, [{atoms}]⟩")
        };
        let before = system(&original, &old_public);
        let after = system(&actual, &new_public);
        let emit = |a: &str, b: &str, expected: bool| {
            format!(
                "example : Projection.replay {a} {b} {maps} = {expected} := by decide +kernel\n"
            )
        };
        out.push_str(&emit(&before, &after, true));
        out.push_str("-- sharing would constrain a visible sibling\n");
        let other = usize::from(focus == 0);
        out.push_str(&emit(
            &system(&original, &original[other].ports),
            &system(&actual, &actual[other].ports),
            false,
        ));
        for i in 2..original[other].ports.len() {
            out.push_str("-- dependency on a sibling answer or row\n");
            out.push_str(&emit(
                &system(&original, &original[other].ports[i..=i]),
                &system(&actual, &actual[other].ports[i..=i]),
                false,
            ));
        }

        // Keep both labels equal across the forward map. The reverse
        // witness alone catches a hidden request at a different site.
        let (mut lhs, mut rhs) = (original, actual);
        lhs[other].member += 1;
        rhs[other].member += 1;
        out.push_str("-- different hidden dictionary contract\n");
        out.push_str(&emit(
            &system(&lhs, &old_public),
            &system(&rhs, &new_public),
            false,
        ));
    }
}
