//! Reduce a numeric tuple without constructing the intermediate tuples
//! or their partial applications. The caller still owns the initial
//! tuple and the original Step if any item cannot be represented.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn carry_fields(&mut self, fun: Src, seq: Src, fields: &[V]) -> Option<V> {
        if !(2..=MAX_FIELDS).contains(&fields.len()) {
            return None;
        }
        let sequence = self.read(seq).ok()?;
        let (source, len) = Source::from(&sequence)?;
        if !(256..=MAX_CELLS).contains(&len) {
            return None;
        }
        let callee = self.read(fun).ok()?;
        let (id, up) = match &callee {
            V::Function(id) => (*id, &[][..]),
            V::Closure(id, c) if c.guard.is_none() => (*id, c.captures.as_slice()),
            _ => return None,
        };
        let mut seeds = SmallVec::<[Kind; MAX_FIELDS]>::new();
        let mut start = [0; MAX_FIELDS];
        for (i, v) in fields.iter().enumerate() {
            let word = Word::number(v)?;
            let kind = Kind::of(word)?;
            start[i] = kind.pack(word)?;
            seeds.push(kind);
        }
        let Some(plan) = real::carry::<TRACE>(self.p, id, up, fields.len()) else {
            let seeds: SmallVec<[Word; MAX_FIELDS]> =
                fields.iter().map(Word::number).collect::<Option<_>>()?;
            return self.with_columns(id, up, &source, len, &seeds);
        };
        let mut words = [Word::Unit; real::SLOTS];
        plan.bind(self.p, up, &mut words)?;
        let (cols, item) = Axis::prepare(&source, 0, len)?;
        let code = Kernel::lower_fields(&plan, &words, &seeds, item, None)?;
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Range(0),
            cols,
            height: 1,
            width: len,
        };
        let env = code.arguments(&words)?;
        let (state, native) = self.lanes.get_or_insert_with(Default::default).run(
            &code,
            &grid,
            &env,
            start,
            &mut Vec::new(),
        )?;
        if TRACE {
            self.report.grouped_steps += len;
            if native {
                self.report.native_steps += len;
            }
            let nested = len * code.counts.0;
            self.report.reduced += len;
            self.report.nested_numeric += nested;
            self.report.numeric_calls += len + nested;
            self.report.calls +=
                len * (1 + usize::from(self.p.functions[id as usize].next.is_some())) + nested;
            self.report.tails += len * code.counts.1;
        }
        Some(V::components(
            seeds
                .into_iter()
                .zip(state)
                .map(|(kind, x)| kind.unpack(x).expand())
                .collect(),
        ))
    }
}
