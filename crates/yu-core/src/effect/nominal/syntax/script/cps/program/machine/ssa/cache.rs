//! A Step has fixed operands and exits within one immutable Program.
//! Several handler tables or cell layouts can reach that same Step.
//! Only successful conversions are retained. Contention is a miss.
use super::*;
use std::sync::Mutex;

const CAPACITY: usize = 8;

#[derive(Default)]
pub(in super::super::super) struct PlanCache {
    plans: Mutex<Vec<Arc<Template>>>,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    ranges: std::sync::atomic::AtomicUsize,
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
impl PlanCache {
    // A first short direct map cannot pay for lowering if there is no
    // machine code yet. One bit per PC bucket is only a hint: a collision
    // takes the ordinary plan path sooner. It never selects a plan.
    pub(super) fn first_range(&self, pc: usize) -> bool {
        use std::sync::atomic::Ordering::Relaxed;
        let bit = 1usize.wrapping_shl(pc as u32);
        self.ranges.load(Relaxed) & bit == 0 && self.ranges.fetch_or(bit, Relaxed) & bit == 0
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ssa_plan(&mut self, site: Site) -> Option<(Arc<Template>, Bindings)> {
        if let Ok(mut plans) = self.p.ssa.plans.try_lock() {
            for i in 0..plans.len() {
                let body = &plans[i];
                if body.pc == self.pc
                    && body.site == Some(site)
                    && let Some(args) = body.rebind(self)
                {
                    let body = Arc::clone(body);
                    plans[..=i].rotate_right(1);
                    self.report.ssa_plan_hits += 1;
                    return Some((body, args));
                }
            }
        }
        let (body, args) = lower::build(self, site)?;
        body.permits(self)?;
        let body = Arc::new(body);
        if let Ok(mut plans) = self.p.ssa.plans.try_lock() {
            plans.truncate(CAPACITY - 1);
            plans.insert(0, Arc::clone(&body));
        }
        self.report.ssa_plan_builds += 1;
        Some((body, args))
    }
}

impl Template {
    // The permissions on crossed callbacks belong to this invocation.
    fn permits<const T: bool>(&self, m: &Machine<'_, T>) -> Option<()> {
        if let Some(h) = self.handler {
            for (at, guard) in &self.bindings {
                if matches!(guard, Guard::Function(..) | Guard::Partial(_)) {
                    m.ssa_callable(h.key, &at.read(m)?)?;
                }
            }
        }
        Some(())
    }

    fn rebind<const T: bool>(&self, m: &Machine<'_, T>) -> Option<Bindings> {
        // A fresh state also resets the number of resumed requests to zero.
        self.permits(m)?;
        let mut args = Bindings::default();
        args.state.resize(self.plan.outputs.len(), 0);
        if let Some(h) = self.handler {
            match (h.value, m.ssa_seed(h.key, h.table)?) {
                (Some(slot), Some(seed)) => args.state[slot] = seed,
                (None, None) => (),
                _ => return None,
            }
        }
        // Recheck every distinct reference, including aliases. This keeps
        // both the version partition and the disjointness from local reads.
        for &(i, offset) in &self.references {
            if m.cell(Src::Local(i)).ok()? != m.base.checked_add(offset)? {
                return None;
            }
        }
        if self.tuple_width != 0 {
            let Site::Fold { acc, .. } = self.site? else {
                return None;
            };
            let V::Tuple(fields, false) = m.regs.get(m.base + acc as usize)? else {
                return None;
            };
            if fields.len() != self.tuple_width {
                return None;
            }
            for (slot, v) in fields.iter().enumerate() {
                let (kind, bits) = Kind::pack(Word::number(v)?)?;
                if kind != self.plan.nodes[self.plan.outputs[slot]].kind {
                    return None;
                }
                args.state[slot] = bits;
            }
        }
        for &(offset, slot) in &self.cells {
            let word = Word::number(m.regs.get(m.base.checked_add(offset)?)?)?;
            let (kind, bits) = Kind::pack(word)?;
            if kind != self.plan.nodes[self.plan.outputs[slot]].kind {
                return None;
            }
            args.state[slot] = bits;
        }
        for (location, guard) in &self.bindings {
            let value = location.read(m)?;
            guard.bind(&value, &mut args)?;
        }
        Some(args)
    }
}

// A cached plan identifies the closure and the route to each captured
// value. The closure itself, its arrays and their lengths belong to one run.
#[derive(Clone)]
pub(super) struct Location {
    pub root: Src,
    pub captures: SmallVec<[Part; 2]>,
}

#[derive(Clone, Copy)]
pub(super) enum Part {
    Capture(usize),
    Project(u32),
    Target,
    Argument(usize),
}

impl Location {
    pub(super) fn new(root: Src) -> Self {
        Self {
            root,
            captures: SmallVec::new(),
        }
    }

    pub(super) fn read<const T: bool>(&self, m: &Machine<'_, T>) -> Option<V> {
        let mut value = m.read(self.root).ok()?;
        for part in &self.captures {
            value = match *part {
                Part::Target => {
                    let V::Partial(p) = value.numeric_view()? else {
                        return None;
                    };
                    p.callee.clone()
                }
                Part::Argument(i) => {
                    let V::Partial(p) = value.numeric_view()? else {
                        return None;
                    };
                    p.args.get(i)?.clone()
                }
                Part::Capture(i) => {
                    let V::Closure(_, c) = value.numeric_view()? else {
                        return None;
                    };
                    c.captures.get(i)?.clone()
                }
                Part::Project(id) => value.project(m.p.projections.get(id as usize)?).ok()?,
            };
        }
        Some(value)
    }
}

pub(super) enum Guard {
    Word(Kind),
    Seed(Kind, usize),
    Column(Kind),
    Short(lower::short::Shape),
    Pairs,
    Products(Arc<RowLayout>),
    Function(u32, usize),
    Partial(usize),
    Object,
}

impl Guard {
    fn bind(&self, value: &V, args: &mut Bindings) -> Option<()> {
        match *self {
            Self::Seed(expected, slot) => {
                let (kind, bits) = Kind::pack(Word::number(value)?)?;
                (kind == expected).then_some(())?;
                args.state[slot] = bits;
            }
            Self::Word(expected) => {
                let (kind, bits) = Kind::pack(Word::number(value)?)?;
                (kind == expected).then_some(())?;
                args.inputs.push(bits);
            }
            Self::Short(expected) => {
                // A rejected binding discards this entire activation.
                if lower::short::Shape::bind(value, args)? != expected {
                    return None;
                }
            }
            Self::Object => {
                matches!(
                    value,
                    V::Struct(_, false) | V::Record(_, false) | V::Tuple(_, false)
                )
                .then_some(())?;
            }
            Self::Pairs => args.columns.push(Column::pairs(value)?),
            Self::Products(ref layout) => {
                let c = Column::products(value)?;
                Arc::ptr_eq(layout, c.layout()?).then_some(())?;
                args.columns.push(c);
            }
            Self::Column(expected) => {
                if value.mobile() {
                    return None;
                }
                let column = Column::new(value)?;
                (column.kind() == expected).then_some(())?;
                args.columns.push(column);
            }
            Self::Partial(width) => {
                let V::Partial(p) = value.numeric_view()? else {
                    return None;
                };
                (p.args.len() == width).then_some(())?;
            }
            Self::Function(id, width) => match value.numeric_view()? {
                V::Function(i) if *i == id && width == 0 => (),
                V::Closure(i, c) if *i == id && c.guard.is_none() && c.captures.len() == width => {
                    ()
                }
                _ => return None,
            },
        }
        Some(())
    }
}
