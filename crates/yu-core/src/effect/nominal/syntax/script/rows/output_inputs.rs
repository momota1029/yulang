//! OutputInputs.mask_exact. For each opened signature, index the
//! operands already flowing through a derived result. A use still
//! creates its own ports and all its arithmetic requirements.
use super::{Id, Instance, Requirement};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

type Operands<'a> = SmallVec<[&'a [Id]; 1]>;
type Mask = SmallVec<[bool; 8]>;

#[derive(Default)]
pub(super) struct Derived<'a> {
    by_carrier: Option<Box<FxHashMap<Id, Operands<'a>>>>,
}

impl Instance<'_> {
    pub(super) fn for_output_input(&mut self, inputs: &[Id], mut visit: impl FnMut(&mut Self, Id)) {
        let demands = self.arithmetic;
        if inputs.len() <= 1 || demands.is_empty() {
            for &i in inputs {
                visit(self, i);
            }
        } else if demands.len() == 1 || inputs.len().saturating_mul(demands.len()) <= 16 {
            // Do not build a table or collect a mask just to skip a few
            // edges. Keep the reference short circuit on these small rows.
            for &i in inputs {
                if !covered(demands, inputs, i) {
                    visit(self, i);
                }
            }
        } else {
            let skip = self.derived.hidden(demands, inputs);
            for (position, &i) in inputs.iter().enumerate() {
                if skip.get(position) != Some(&true) {
                    visit(self, i);
                }
            }
        }
    }
}

impl<'a> Derived<'a> {
    // The empty mask means no exclusions. Preserve the original
    // occurrence order, even when distinct inputs open to one port.
    pub(super) fn hidden(&mut self, demands: &'a [Requirement], inputs: &[Id]) -> Mask {
        if inputs.len() <= 1 {
            return Mask::new();
        }
        // The inverse search assumes a unique position for each ID.
        if !inputs.windows(2).all(|p| p[0] < p[1]) {
            return direct(demands, inputs);
        }
        let index = self.by_carrier.get_or_insert_with(|| {
            #[cfg(test)]
            tests::BUILT.set(tests::BUILT.get() + demands.len());
            let mut groups = FxHashMap::<Id, Operands>::default();
            for d in demands {
                if d.derived() {
                    groups.entry(d.carrier).or_default().push(&d.inputs);
                }
            }
            Box::new(groups)
        });
        let mut mask = Mask::new();
        for carrier in inputs {
            #[cfg(test)]
            tests::PROBES.set(tests::PROBES.get() + 1);
            let Some(groups) = index.get(carrier) else {
                continue;
            };
            for &operands in groups {
                if mask.is_empty() {
                    mask.resize(inputs.len(), false);
                }
                // Project the union directly onto this output. A small
                // result of a wide operation need not scan every operand.
                if operands.len() < inputs.len() && operands.is_sorted() {
                    for i in operands {
                        if let Ok(slot) = inputs.binary_search(i) {
                            mask[slot] = true;
                        }
                    }
                } else {
                    for (slot, i) in inputs.iter().enumerate() {
                        if !mask[slot] && operands.binary_search(i).is_ok() {
                            mask[slot] = true;
                        }
                    }
                }
            }
        }
        #[cfg(test)]
        assert!(
            direct(demands, inputs)
                .iter()
                .enumerate()
                .all(|(j, &b)| b == (mask.get(j) == Some(&true)))
        );
        mask
    }
}

fn covered(demands: &[Requirement], inputs: &[Id], i: Id) -> bool {
    demands.iter().any(|d| {
        #[cfg(test)]
        tests::VISITS.set(tests::VISITS.get() + 1);
        d.derived()
            && inputs.binary_search(&d.carrier).is_ok()
            && d.inputs.binary_search(&i).is_ok()
    })
}

fn direct(demands: &[Requirement], inputs: &[Id]) -> Mask {
    inputs
        .iter()
        .map(|&i| covered(demands, inputs, i))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::{Arithmetic, Bound};
    use super::*;

    use std::cell::Cell;
    thread_local! {
        pub(super) static BUILT: Cell<usize> = const { Cell::new(0) };
        pub(super) static PROBES: Cell<usize> = const { Cell::new(0) };
        pub(super) static VISITS: Cell<usize> = const { Cell::new(0) };
    }

    fn demand(carrier: Id, inputs: Vec<Id>) -> Requirement {
        Requirement {
            carrier,
            inputs,
            operands: None,
            sites: Vec::new(),
            op: Arithmetic::Add,
            lower: Bound::NEVER,
            structures: Vec::new(),
            output: None,
        }
    }

    #[test]
    fn compare_all_small_inputs_including_repeated_carriers_and_real_results() {
        let mut div = demand(4, vec![1, 2]);
        div.op = Arithmetic::Div;
        div.output = Some((9, None));
        let ds = [
            demand(2, vec![0]),
            demand(2, vec![1]),
            demand(3, (4..32).collect()),
            demand(6, vec![2, 6]),
            div,
        ];
        let mut index = Derived::default();
        for mask in 0..256 {
            let xs: Vec<_> = (0..8).filter(|i| mask & (1 << i) != 0).collect();
            let blocked = index.hidden(&ds, &xs);
            let kept: Vec<_> = xs
                .iter()
                .enumerate()
                .filter_map(|(i, &x)| (blocked.get(i) != Some(&true)).then_some(x))
                .collect();
            let expected: Vec<_> = xs
                .iter()
                .copied()
                .filter(|&x| !(xs.contains(&2) && x < 2 || xs.contains(&3) && x >= 4))
                .collect();
            assert_eq!(kept, expected);
        }
        for xs in [[2, 0, 2], [1, 1, 2]] {
            assert_eq!(index.hidden(&ds, &xs), direct(&ds, &xs));
        }
    }

    #[test]
    fn wide_opening_probes_once_per_occurrence_across_output_columns() {
        BUILT.set(0);
        PROBES.set(0);
        VISITS.set(0);
        const N: usize = 512;
        let ds: Vec<_> = (0..N).map(|i| demand(N + i, vec![i])).collect();
        let mut index = Derived::default();
        let ids: Vec<_> = (0..2 * N).collect();
        let mask = index.hidden(&ds, &ids);
        assert_eq!(mask.len(), 2 * N);
        assert!(mask[..N].iter().all(|b| *b));
        assert!(mask[N..].iter().all(|b| !*b));
        for i in 0..N {
            assert_eq!(&index.hidden(&ds, &[i, N + i])[..], &[true, false]);
        }
        assert_eq!(BUILT.get(), N);
        assert_eq!(PROBES.get(), 4 * N);
        assert_eq!(VISITS.get(), 3 * N * N + N);
    }

    #[test]
    fn small_and_indexed_outputs_preserve_the_same_subsequence() {
        let ds: Vec<_> = (0..9).map(|i| demand(2 * i + 1, vec![2 * i])).collect();
        for m in 0..=ds.len() {
            for n in 0..=18 {
                let mut instance = Instance {
                    arithmetic: &ds[..m],
                    ..Instance::default()
                };
                let xs: Vec<_> = (0..n).collect();
                let mut got = Vec::new();
                instance.for_output_input(&xs, |_, i| got.push(i));
                let expected: Vec<_> = (0..n)
                    .filter(|&i| i % 2 == 1 || i / 2 >= m || i + 1 >= n)
                    .collect();
                assert_eq!(got, expected);
                assert_eq!(
                    instance.derived.by_carrier.is_some(),
                    m > 1 && n > 1 && n * m > 16
                );
            }
        }
    }

    #[test]
    fn distinct_arithmetic_results_use_the_shared_index() {
        use crate::effect::nominal::syntax::Prelude;
        let lib = Prelude::standard().unwrap();
        // Vary the formal. With x+0, ..., x+127 the projection
        // can collapse all operations before this opening.
        let names = (0..128)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let items = (0..128)
            .map(|i| format!("x{i}+1"))
            .collect::<Vec<_>>()
            .join(",");
        let args = (0..128)
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        for (left, right) in [("[", "]"), ("(", ")")] {
            let mut src = format!("our wide ({names}) = {left}{items}{right}\n");
            for i in 0..16 {
                src.push_str(&format!("my r{i} = wide ({args})\n"));
            }
            BUILT.set(0);
            PROBES.set(0);
            VISITS.set(0);
            lib.check_at(src.into(), None, false).unwrap();
            let (built, probes, visits) = (BUILT.get(), PROBES.get(), VISITS.get());
            eprintln!(
                "{left}{right} requirements {built}, lookups {probes}, reference visits {visits}"
            );
            assert!(built > 0 && probes > 0 && built + probes < visits);
        }
    }
}
