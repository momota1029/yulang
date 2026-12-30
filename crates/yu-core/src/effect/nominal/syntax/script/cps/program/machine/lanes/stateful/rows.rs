//! One mutable flat list, with small integer fields in a single nominal
//! layout. Transpose into private columns for this invocation only. In
//! particular two entries may point to the very same immutable structure.
use super::*;
use value::{Elements, Sequence};

#[derive(Clone, Copy)]
pub(super) struct Table {
    pub place: Place,
    pub layout: usize,
}

pub(super) type Fields = [Slot; MAX_ARRAYS];
pub(super) type Writes = SmallVec<[(Slot, Fields); 2]>;

pub(super) fn layout(p: &Program, v: &V) -> Option<usize> {
    let V::List(0, items) = v else { return None };
    let Sequence::Flat(xs, Elements::Plain) = &**items else {
        return None;
    };
    let V::Struct(first, false) = xs.front()? else {
        return None;
    };
    if !(1..=MAX_ARRAYS).contains(&first.layout.keys.len()) {
        return None;
    }
    p.layouts.iter().position(|l| Arc::ptr_eq(l, &first.layout))
}

// No column changes between reading the lengths and doing the writes.
// Check every destination before publishing any, in statement order.
pub(super) fn commit(
    stores: &[(Slot, Fields)],
    bank: &Bank,
    memory: &mut Memory<'_>,
) -> Option<()> {
    for &(key, _) in stores {
        memory.first()?.get(bank[key as usize])?;
    }
    for &(key, values) in stores {
        let i = bank[key as usize];
        for (column, src) in memory.iter_mut().zip(values) {
            column.write(i, bank[src as usize])?;
        }
    }
    Some(())
}

impl Table {
    pub(super) fn run(
        self,
        p: &Program,
        v: &mut V,
        plan: &Plan,
        window: &mut Window,
    ) -> Option<usize> {
        let layout = p.layouts.get(self.layout)?;
        let V::List(0, owner) = v else { return None };
        let Sequence::Flat(xs, Elements::Plain) = &**owner else {
            return None;
        };
        let width = layout.keys.len();
        // Bound the work before a possible early exit. Do not transpose
        // a huge input merely to touch a few elements.
        if xs.is_empty() || xs.len() > window.len.min(16384) {
            return None;
        }
        let mut data: SmallVec<[Vec<i64>; MAX_ARRAYS]> =
            (0..width).map(|_| Vec::with_capacity(xs.len())).collect();
        for entry in xs {
            let V::Struct(row, false) = entry else {
                return None;
            };
            if !Arc::ptr_eq(&row.layout, layout) || row.fields.len() != width {
                return None;
            }
            for (column, field) in data.iter_mut().zip(&row.fields) {
                let V::Small(n) = field else { return None };
                column.push(*n);
            }
        }
        let mut memory = data
            .iter_mut()
            .map(|column| memory::Column::Write(column))
            .collect();
        let done = portable::run::<false>(plan, window, &mut memory, 0..window.len);
        drop(memory);
        if done != 0 && plan.exits.iter().any(|exit| !exit.rows.is_empty()) {
            let Sequence::Flat(xs, _) = Rc::make_mut(owner) else {
                unreachable!()
            };
            for (i, entry) in xs.iter_mut().enumerate() {
                let V::Struct(row, _) = entry else {
                    unreachable!()
                };
                if row
                    .fields
                    .iter()
                    .zip(&data)
                    .all(|(field, col)| matches!(field,V::Small(n) if *n==col[i]))
                {
                    continue;
                }
                for (field, col) in Rc::make_mut(row).fields.iter_mut().zip(&data) {
                    *field = V::Small(col[i]);
                }
            }
        }
        Some(done)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: &str = r#"struct item {k: int, n: int}
my start = item {k: 9,n: 7}
my original = [start,start,start,start]
"#;
    fn check(code: &str, steps: usize) {
        let lib = Prelude::standard().unwrap();
        let (script, p) = lib
            .compile_cps_at(format!("{DATA}{code}").into(), None)
            .unwrap();
        let mut out = Vec::new();
        script
            .run_with_host(
                &mut out,
                65536,
                crate::effect::nominal::syntax::script::Host::Preview,
            )
            .unwrap();
        let mut t = Report::default();
        assert_eq!(execute::<false>(&p.0, 65536, &mut t, None).unwrap(), out);
        assert_eq!(t.table_steps, steps);
        assert_eq!(p.observe(65536).unwrap().0, out);
    }

    #[test]
    fn overlap_keeps_the_last_write_and_the_original_rows() {
        check(
            r#"my f n =
    my $xs = original
    for i in 0..<n:
        my j = std::int::mod i 4
        my x = $xs[j]
        &xs[j] = item {k: x.n, n: x.k+1}
        &xs[j] = item {k: x.k+i, n: x.n-2}
    $xs
say: (f 102,original)
say: start.k"#,
            102,
        )
    }
    #[test]
    fn a_read_after_a_store_sees_the_new_row() {
        check(
            r#"my f n =
    my $xs = original
    for i in 0..<n:
        my j = std::int::mod i 4
        my x = $xs[j]
        &xs[j] = item {k: x.n, n: x.k+1}
        my y = $xs[j]
        &xs[j] = item {k: y.n, n: x.n+i}
    $xs
say: (f 106, original)"#,
            0,
        )
    }
    #[test]
    fn a_late_overflow_resumes_before_the_first_write_of_the_step() {
        check(
            r#"my f n =
    my $xs = original
    for i in 0..<n:
        my p = $xs[0]
        my q = $xs[1]
        &xs[0] = item {k: p.k+1,n: i}
        &xs[1] = item {k: q.k,n: q.n*2}
    $xs
say: (f 100,original)"#,
            60,
        )
    }
}
