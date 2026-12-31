//! A table plan has one private, rectangular buffer. No addresses,
//! layouts from the VM or loop-carried values live across invocations.
use super::*;
use recent::Entry;
#[cfg(test)]
use recent::{CAPACITY, RECENT};

const THRESHOLD: usize = 32_768;
const PREFIX: usize = 2_048;

fn site(plan: &Plan, width: usize) -> Option<Rc<Entry>> {
    recent::entry(plan, width, true)
}

impl Entry {
    fn compile(&self) -> Option<Executable> {
        let plan = &self.plan;
        if plan.table.is_none()
            || !plan.vectors.is_empty()
            || plan.inner.is_some()
            || plan.exits.iter().any(|e| e.indexed.is_some())
            || !(1..=MAX_ARRAYS).contains(&self.width)
        {
            return None;
        }
        let access = smallvec::smallvec![Access::Rows(self.width)];
        let function = Function::new(|f| compile::<false>(f, plan, &access))?;
        Some(Executable { function, access })
    }
}

pub(in super::super) fn run<const N: usize>(
    plan: &Plan,
    window: &mut Window,
    data: &mut Vec<[i64; N]>,
    report: &mut Report,
) -> usize {
    // Leave short loops alone. A fresh VM running a medium-sized loop
    // contributes only its completed work towards the next compilation.
    let end = window.len;
    let Some(site) = (end >= 256).then(|| site(plan, N)).flatten() else {
        return portable::run::<false>(plan, window, data, 0..end);
    };
    let mut start = 0;
    if site.code.get().is_none() && site.completed.get() < THRESHOLD {
        let long = window.finite && end >= THRESHOLD;
        let limit = if long { PREFIX } else { end };
        start = portable::run::<false>(plan, window, data, 0..limit);
        site.charge(start);
        if !long || start != limit {
            return start;
        }
    }
    // Pin the module outside the TLS borrow. On a native side exit all
    // earlier rows and scalar carries already reflect the committed prefix.
    if let Some(code) = site.code.get_or_init(|| site.compile()) {
        let mut memory = smallvec::smallvec![memory::Column::Write(data.as_flattened_mut())];
        if let Some(done) = code.run(window, &mut memory, start) {
            report.local_native_steps += done;
            return start + done;
        }
    }
    portable::run::<false>(plan, window, data, start..end)
}

impl Body<'_> {
    // RowCommits.offset. The unsigned bound check rejects negative
    // indices, and the allocation holds exactly len * width words.
    pub(super) fn row_address(
        &self,
        f: &mut FunctionBuilder,
        index: Reg,
        width: usize,
    ) -> Option<Reg> {
        let column = self.checked(f, 0, index)?;
        if column.mode != Access::Rows(width) {
            return None;
        }
        let offset = f.ins().imul_imm_s(index, (width * 8) as i64);
        Some(f.ins().iadd(column.data, offset))
    }

    pub(super) fn store_rows(
        &self,
        f: &mut FunctionBuilder,
        slots: &Registers,
        exit: &Exit,
    ) -> Option<()> {
        let Access::Rows(width) = self.columns.first()?.mode else {
            return None;
        };
        // RowCommits.staged. No guards may remain after the first store.
        // All fields are SSA values from before any of these stores.
        let mut addresses = SmallVec::<[Reg; MAX_FIELDS]>::new();
        for &(key, _) in &exit.rows {
            addresses.push(self.row_address(f, slots[key as usize]?, width)?);
        }
        for (at, (_, values)) in addresses.into_iter().zip(&exit.rows) {
            for (i, &src) in values[..width].iter().enumerate() {
                f.ins().store(
                    MemFlagsData::new(),
                    slots[src as usize]?,
                    at,
                    (i * 8) as i32,
                );
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
