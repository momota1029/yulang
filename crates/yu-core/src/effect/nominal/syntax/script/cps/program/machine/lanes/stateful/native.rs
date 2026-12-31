//! Native entry for checked stateful iterations. A branch can leave
//! the loop only through its header state or a fully checked commit.
use super::super::native::{Function, address, emit};
use super::*;

mod fill;
mod recent;
pub(super) mod table;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, Value as Reg,
    condcodes::IntCC,
    types::{F64, I64},
};
use cranelift_frontend::FunctionBuilder;

#[derive(Default)]
pub(super) struct Site {
    seen: usize,
    probed: bool,
    local: std::cell::OnceCell<Option<Executable>>,
    shared: Option<Rc<recent::Entry>>,
}

impl Site {
    pub(super) fn run<const TRACE: bool>(
        &mut self,
        plan: &Plan,
        window: &mut Window,
        memory: &mut Memory<'_>,
        report: &mut Report,
    ) -> usize {
        let mut start = 0;
        if let Some(code) = self.prepare::<TRACE>(plan, window) {
            // FirstColumn.tail: a writable range needs a committed write.
            // A uniform column can also stop on the first item without
            // allocating. Never replay a completed item.
            if window.len > 1
                && memory.iter().any(|c| {
                    matches!(
                        c,
                        memory::Column::Range { owner: Some(_), .. }
                            | memory::Column::Uniform { .. }
                    )
                })
            {
                if portable::run::<TRACE>(plan, window, memory.as_mut_slice(), 0..1) == 0 {
                    return 0;
                }
                start = 1;
            }
            let prior = plan.inner_steps(window);
            if let Some(n) = code.run(window, memory, start) {
                report.local_native_steps += n + plan.inner_steps(window) - prior;
                return start + n;
            }
        }
        let n = portable::run::<TRACE>(plan, window, memory.as_mut_slice(), start..window.len);
        self.record::<TRACE>(plan, n);
        n
    }
}

// A call owns this table only for the lifetime of its borrowed columns.
// Keep lengths next to their bases; no address is part of the compiled site.
#[repr(C)]
struct Buffer {
    data: *mut i64,
    len: usize,
    first: i64,
}

type Entry = unsafe extern "C" fn(*mut i64, i64, usize, *const Buffer) -> usize;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Read,
    ReadInt,
    Write,
    WriteItem,
    Rows(usize),
}

struct Executable {
    function: Function,
    access: SmallVec<[Access; MAX_ARRAYS]>,
}

impl Executable {
    fn new<const TRACE: bool>(plan: &Plan) -> Option<Self> {
        let mut access = plan
            .vectors
            .iter()
            .map(|v| match (v.written, v.kind) {
                (true, _) => Access::Write,
                (false, Kind::Int) => Access::ReadInt,
                _ => Access::Read,
            })
            .collect::<SmallVec<[_; MAX_ARRAYS]>>();
        // A missing store, a different column or any other index on
        // a successful path rules out a common bound for this window.
        if let Some(Indexed::One(id, ITEM, _)) = plan.exits.first()?.indexed
            && plan.exits.iter().all(
                |exit| matches!(exit.indexed, Some(Indexed::One(other, ITEM, _)) if other == id),
            )
        {
            let mode = access.get_mut(id as usize)?;
            if *mode != Access::Write {
                return None;
            }
            *mode = Access::WriteItem;
        }
        let function = Function::new(|f| compile::<TRACE>(f, plan, &access))?;
        Some(Self { function, access })
    }

    fn run(&self, window: &mut Window, memory: &mut Memory<'_>, start: usize) -> Option<usize> {
        if memory.len() != self.access.len() {
            return None;
        }
        // start is an existing item, bounded by Window::new.
        let first = window.first.checked_add(i64::try_from(start).ok()?)?;
        let mut count = window.len.checked_sub(start)?;
        let mut buffers = SmallVec::<[Buffer; MAX_ARRAYS]>::new();
        for (column, &mode) in memory.iter_mut().zip(&self.access) {
            column.expand_uniform()?;
            let (data, len, first) = match (mode, column) {
                (Access::Read | Access::ReadInt, memory::Column::Read(xs)) => {
                    (xs.as_ptr().cast_mut(), xs.len(), 0)
                }
                (Access::Write | Access::WriteItem, memory::Column::Write(xs)) => {
                    if mode == Access::WriteItem {
                        // CommonStore.exact. For first < 0 the unsigned
                        // value exceeds every slice length and gives 0.
                        count = count.min(xs.len().saturating_sub(first as usize));
                    }
                    (xs.as_mut_ptr(), xs.len(), 0)
                }
                (Access::Rows(width), memory::Column::Write(xs))
                    if (1..=MAX_ARRAYS).contains(&width) && xs.len() % width == 0 =>
                {
                    (xs.as_mut_ptr(), xs.len() / width, 0)
                }
                (Access::ReadInt, memory::Column::Range { range, owner: None }) => {
                    (std::ptr::null_mut(), range.len, range.first)
                }
                // A writable range still needs a successful checked store.
                _ => return None,
            };
            buffers.push(Buffer { data, len, first });
        }
        let ptr = self.function.pointer()?;
        // SAFETY: compile emits four 64-bit arguments and a 64-bit
        // prefix length. It checks all bank and table offsets and emits
        // stores only for writable entries. WriteItem uses first+pos
        // with pos < count, bounded above by this live slice's length.
        // Rows checks the index against the number of complete rows
        // before scaling to a byte offset within the same mutable slice.
        // Other accesses check their own live column. Only ReadInt
        // accepts null, branching to addition instead of the load.
        // Binding excluded aliases and detached snapshots. The code
        // borrows the table only for this synchronous call.
        let entry = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        Some(unsafe { entry(window.slots.as_mut_ptr(), first, count, buffers.as_ptr()) })
    }
}

fn compile<const TRACE: bool>(
    f: &mut FunctionBuilder,
    plan: &Plan,
    access: &[Access],
) -> Option<&'static str> {
    let sig = &mut f.func.signature;
    sig.params.extend([I64; 4].map(AbiParam::new));
    sig.returns.push(AbiParam::new(I64));
    let entry = f.create_block();
    let head = f.create_block();
    let body = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let [bank, first, count, table] = *f.block_params(entry).first_chunk::<4>()?;
    let mut columns = SmallVec::<[ColumnRegs; MAX_ARRAYS]>::new();
    for (id, &mode) in access.iter().enumerate() {
        let base = id.checked_mul(size_of::<Buffer>())?;
        let mut field = |offset| {
            let at = i32::try_from(base.checked_add(offset)?).ok()?;
            Some(f.ins().load(I64, MemFlagsData::new(), table, at))
        };
        columns.push(ColumnRegs {
            data: field(std::mem::offset_of!(Buffer, data))?,
            len: field(std::mem::offset_of!(Buffer, len))?,
            first: if mode == Access::ReadInt {
                Some(field(std::mem::offset_of!(Buffer, first))?)
            } else {
                None
            },
            mode,
        });
    }
    let zero = f.ins().iconst(I64, 0);
    let mut slots = [None; real::SLOTS];
    let mut carried = vec![];
    let mut args = vec![BlockArg::from(zero)];
    for &(slot, value) in &plan.literals {
        *slots.get_mut(slot as usize)? = Some(f.ins().iconst(I64, value));
    }
    for &Input { slot, place, .. } in &plan.inputs {
        let reg = slots.get_mut(slot as usize)?;
        let value = f
            .ins()
            .load(I64, MemFlagsData::new(), bank, 8 * i32::from(slot));
        *reg = Some(value);
        if matches!(place, Place::Cell(_)) {
            carried.push(slot);
            args.push(value.into());
        }
    }
    for slot in plan.inner.into_iter().chain(TRACE.then_some(PRIMITIVES)) {
        carried.push(slot);
        let count = f
            .ins()
            .load(I64, MemFlagsData::new(), bank, 8 * i32::from(slot));
        args.push(count.into());
    }
    let pos = f.append_block_param(head, I64);
    for &slot in &carried {
        *slots.get_mut(slot as usize)? = Some(f.append_block_param(head, I64));
    }
    f.ins().jump(head, &args);
    f.switch_to_block(head);
    let more = f.ins().icmp(IntCC::UnsignedLessThan, pos, count);
    f.ins().brif(more, body, &[], done, &[]);
    f.switch_to_block(body);
    slots[ITEM as usize] = Some(f.ins().iadd(first, pos));
    let shared = if plan.exits.len() > 1 {
        columns
            .iter()
            .position(|c| c.mode == Access::WriteItem)
            .map(|id| {
                let store = f.create_block();
                // The word to store followed by the next scalar values.
                for _ in 0..=carried.len() {
                    f.append_block_param(store, I64);
                }
                (id as Slot, store)
            })
    } else {
        None
    };
    let loop_body = Body {
        shared,
        head,
        done,
        pos,
        columns: &columns,
        carried: &carried,
    };
    loop_body.emit(f, plan, slots)?;
    if let Some((id, store)) = shared {
        f.switch_to_block(store);
        let at = address(f, columns[id as usize].data, slots[ITEM as usize]?);
        let value = f.block_params(store)[0];
        f.ins().store(MemFlagsData::new(), value, at, 0);
        let mut args = Vec::with_capacity(carried.len() + 1);
        args.push(BlockArg::from(f.ins().iadd_imm_s(pos, 1)));
        args.extend(
            f.block_params(store)[1..]
                .iter()
                .copied()
                .map(BlockArg::from),
        );
        f.ins().jump(head, &args);
    }
    f.switch_to_block(done);
    // A miss and a normal end both publish exactly the header values.
    for &slot in &carried {
        f.ins().store(
            MemFlagsData::new(),
            slots[slot as usize]?,
            bank,
            8 * i32::from(slot),
        );
    }
    f.ins().return_(&[pos]);
    Some("yu_local")
}

type Registers = [Option<Reg>; real::SLOTS];

fn split(
    f: &mut FunctionBuilder,
    pending: &mut Vec<(usize, Block, Registers)>,
    target: u16,
    bit: Reg,
    slots: Registers,
) {
    let yes = f.create_block();
    let no = f.create_block();
    let take = f.ins().icmp_imm_s(IntCC::NotEqual, bit, 0);
    f.ins().brif(take, yes, &[], no, &[]);
    pending.push((target as usize, no, slots));
    f.switch_to_block(yes);
}

struct ColumnRegs {
    data: Reg,
    len: Reg,
    first: Option<Reg>,
    mode: Access,
}

struct Body<'a> {
    shared: Option<(Slot, Block)>,
    head: Block,
    done: Block,
    pos: Reg,
    columns: &'a [ColumnRegs],
    carried: &'a [Slot],
}

impl Body<'_> {
    fn checked(&self, f: &mut FunctionBuilder, id: Slot, index: Reg) -> Option<&ColumnRegs> {
        let column = self.columns.get(id as usize)?;
        // Both a live slice and a range validated by Column::bind have
        // length at most 2^63. A negative index fails this unsigned test.
        let bad = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, index, column.len);
        emit::reject(f, self.done, bad);
        Some(column)
    }

    fn load(&self, f: &mut FunctionBuilder, id: Slot, index: Reg) -> Option<Reg> {
        let column = self.checked(f, id, index)?;
        let load = |f: &mut FunctionBuilder| {
            let at = address(f, column.data, index);
            f.ins().load(I64, MemFlagsData::new(), at, 0)
        };
        let Some(first) = column.first else {
            return Some(load(f));
        };
        // RangeInput.indexed and fits. Column::bind checked the last
        // word at this invocation. Never load a range's null address.
        let slice = f.create_block();
        let join = f.create_block();
        let word = f.append_block_param(join, I64);
        let range = f.ins().icmp_imm_s(IntCC::Equal, column.data, 0);
        let value = f.ins().iadd(first, index);
        f.ins().brif(range, join, &[value.into()], slice, &[]);
        f.switch_to_block(slice);
        let x = load(f);
        f.ins().jump(join, &[x.into()]);
        f.switch_to_block(join);
        Some(word)
    }

    // Lowering lays out each branch as two closed subtrees. The
    // pending alternatives share exactly the values before the split.
    fn emit(&self, f: &mut FunctionBuilder, plan: &Plan, mut slots: Registers) -> Option<()> {
        let mut pending = Vec::new();
        for (pc, &op) in plan.code.iter().enumerate() {
            let reg = |s: Slot| slots[s as usize];
            match op {
                Op::Binary(dst, kind, op, x, y) => {
                    let (x, y) = (reg(x)?, reg(y)?);
                    // Carries, memory and joins all retain their word ABI.
                    // Convert only at an operation, preserving NaN normalization.
                    slots[dst as usize] = Some(match kind {
                        Kind::Int => emit::integer(f, self.done, op, x, y)?,
                        Kind::Real => {
                            let a = f.ins().bitcast(F64, MemFlagsData::new(), x);
                            let b = f.ins().bitcast(F64, MemFlagsData::new(), y);
                            let z = emit::float(f, op, a, b, true);
                            f.ins().bitcast(I64, MemFlagsData::new(), z)
                        }
                        Kind::Bit => return None,
                    });
                }
                Op::Division(dst, op, x, y) => {
                    slots[dst as usize] = Some(emit::divide(f, self.done, op, reg(x)?, reg(y)?));
                }
                Op::Not(dst, x) => slots[dst as usize] = Some(f.ins().bxor_imm_u(reg(x)?, 1)),
                Op::Compare(c, skip) => {
                    let (x, y) = (reg(c.x)?, reg(c.y)?);
                    let op = match c.test {
                        Predicate::WordEqual | Predicate::RealEqual => Arithmetic::Eq,
                        Predicate::WordLess | Predicate::RealLess => Arithmetic::Less,
                    };
                    let mut bit = match c.test {
                        Predicate::RealEqual | Predicate::RealLess => {
                            let a = f.ins().bitcast(F64, MemFlagsData::new(), x);
                            let b = f.ins().bitcast(F64, MemFlagsData::new(), y);
                            emit::float(f, op, a, b, false)
                        }
                        Predicate::WordEqual | Predicate::WordLess => {
                            emit::integer(f, self.done, op, x, y)?
                        }
                    };
                    slots[c.dst as usize] = Some(bit);
                    if let Some(dst) = c.inverse {
                        bit = f.ins().bxor_imm_u(bit, 1);
                        slots[dst.get() as usize] = Some(bit);
                    }
                    if skip != 0 {
                        split(f, &mut pending, skip, bit, slots);
                    }
                }
                Op::Lookup(dst, id, i) => {
                    let index = reg(i)?;
                    if let Access::Rows(width) = self.columns.get(id as usize)?.mode {
                        let at = self.row_address(f, index, width)?;
                        for (i, dst) in slots
                            .get_mut(dst as usize..)?
                            .get_mut(..width)?
                            .iter_mut()
                            .enumerate()
                        {
                            *dst = Some(f.ins().load(I64, MemFlagsData::new(), at, (i * 8) as i32));
                        }
                    } else {
                        slots[dst as usize] = Some(self.load(f, id, index)?);
                    }
                }
                Op::Forward(dst, i, at, new, old) => {
                    let hit = f.ins().icmp(IntCC::Equal, reg(i)?, reg(at)?);
                    slots[dst as usize] = Some(f.ins().select(hit, reg(new)?, reg(old)?));
                }
                Op::Unless(c, target) => split(f, &mut pending, target, reg(c)?, slots),
                Op::Commit(_) | Op::Stop => {
                    if let Op::Commit(i) = op {
                        self.commit(f, &slots, plan.exits.get(i as usize)?)?;
                    } else {
                        f.ins().jump(self.done, &[]);
                    }
                    if let Some((target, no, before)) = pending.pop() {
                        if pc + 1 != target {
                            return None;
                        }
                        slots = before;
                        f.switch_to_block(no);
                    } else {
                        return (pc + 1 == plan.code.len()).then_some(());
                    }
                }
            }
        }
        None
    }

    fn commit(&self, f: &mut FunctionBuilder, slots: &Registers, exit: &Exit) -> Option<()> {
        let mut args = Vec::with_capacity(self.carried.len() + 1);
        let next = match (self.shared, exit.indexed) {
            (Some((id, _)), Some(Indexed::One(dst, ITEM, word))) if dst == id => {
                slots[word as usize]?
            }
            (Some(_), _) => return None,
            (None, _) => f.ins().iadd_imm_s(self.pos, 1),
        };
        args.push(BlockArg::from(next));
        let inner = match exit.indexed {
            Some(Indexed::Range(fill)) => Some((fill.count, self.fill(f, slots, fill)?)),
            _ => None,
        };
        for &slot in self.carried {
            let value = if let Some((s, count)) = inner
                && slot == s
            {
                count
            } else if slot == PRIMITIVES {
                f.ins().iadd_imm_s(slots[slot as usize]?, exit.calls as i64)
            } else {
                let src = exit
                    .writes
                    .iter()
                    .find(|&&(dst, _)| dst == slot)
                    .map_or(slot, |&(_, x)| x);
                slots[src as usize]?
            };
            args.push(value.into());
        }
        if !exit.rows.is_empty() {
            self.store_rows(f, slots, exit)?;
        }
        if let Some((_, store)) = self.shared {
            f.ins().jump(store, &args);
            return Some(());
        }
        if let Some(Indexed::One(id, i, x)) = exit.indexed {
            let index = slots[i as usize]?;
            let column = match self.columns.get(id as usize)?.mode {
                Access::WriteItem if i == ITEM => &self.columns[id as usize],
                Access::Write => self.checked(f, id, index)?,
                _ => return None,
            };
            let at = address(f, column.data, index);
            // No guard or effect can intervene between this store and
            // the publication of the next iteration's scalar values.
            f.ins()
                .store(MemFlagsData::new(), slots[x as usize]?, at, 0);
        } else if let Some(Indexed::Many(stores)) = exit.indexed {
            // A later guard may return to the iteration header. Emit
            // every guard before the first store, even on repeated indices.
            let mut pending = SmallVec::<[(_, _); MAX_STORES]>::new();
            for &(id, i, x) in stores.as_slice() {
                let index = slots[i as usize]?;
                let column = self.checked(f, id, index)?;
                if column.mode != Access::Write {
                    return None;
                }
                pending.push((address(f, column.data, index), slots[x as usize]?));
            }
            for (at, value) in pending {
                f.ins().store(MemFlagsData::new(), value, at, 0);
            }
        }
        f.ins().jump(self.head, &args);
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_short_fourth_destination_keeps_the_completed_prefix_only() {
        let vector = |i| Vector {
            place: Place::Cell(Src::Local(i)),
            kind: Kind::Int,
            written: true,
        };
        let mut writes = Stores::default();
        for id in 0..4 {
            writes.push((id, ITEM, 2)).unwrap();
        }
        let plan = Plan {
            inner: None,
            table: None,
            inputs: vec![],
            vectors: (0..4).map(vector).collect(),
            literals: vec![(2, 77)],
            code: vec![Op::Commit(0)],
            exits: vec![Exit {
                writes: SmallVec::new(),
                indexed: Some(Indexed::Many(writes)),
                rows: Box::new([]),
                calls: 0,
            }],
        };
        let code = Executable::new::<false>(&plan).unwrap();
        let mut window = Window {
            offset: 0,
            reaches_end: true,
            first: 0,
            len: 2,
            finite: true,
            slots: [0; BANK_WORDS],
        };
        let mut words = [[1, 2]; 4];
        let mut columns: Memory<'_> = words
            .iter_mut()
            .enumerate()
            .map(|(i, xs)| memory::Column::Write(&mut xs[..if i == 3 { 1 } else { 2 }]))
            .collect();
        assert_eq!(code.run(&mut window, &mut columns, 0), Some(1));
        drop(columns);
        assert_eq!(words, [[77, 2]; 4]);
    }
}
