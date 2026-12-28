//! Native entry for checked stateful iterations. A branch can leave
//! the loop only through its header state or a fully checked commit.
use super::super::native::{Function, address, emit};
use super::*;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, UserFuncName, Value as Reg,
    condcodes::IntCC, types::I64,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Linkage, Module};

#[derive(Default)]
pub(super) struct Site {
    seen: usize,
    attempted: bool,
    compiled: Option<Executable>,
}

impl Site {
    pub(super) fn run<const TRACE: bool>(
        &mut self,
        plan: &Plan,
        window: &mut Window,
        mut memory: Memory<'_>,
        report: &mut Report,
    ) -> usize {
        // An open interval often ends at the first item. Charge only
        // completed work on such sites and never retry a failed build.
        const THRESHOLD: usize = 32_768;
        if !self.attempted && (self.seen >= THRESHOLD || (window.finite && window.len >= THRESHOLD))
        {
            self.attempted = true;
            self.compiled = Executable::new::<TRACE>(plan);
        }
        if let Some(code) = &self.compiled
            && let Some(n) = code.run(window, &mut memory)
        {
            if TRACE {
                report.local_native_steps += n;
            }
            return n;
        }
        let n = portable::run::<TRACE>(plan, window, memory);
        self.seen = self.seen.saturating_add(n);
        n
    }
}

type Entry = unsafe extern "C" fn(*mut i64, i64, usize, *mut i64, usize) -> usize;

struct Executable {
    function: Function,
    writes: bool,
}

impl Executable {
    fn new<const TRACE: bool>(plan: &Plan) -> Option<Self> {
        if plan.vectors.len() > 1 {
            return None;
        }
        let writes = plan.exits.iter().any(|e| e.indexed.is_some());
        let function = Function::new(|module| compile::<TRACE>(module, plan))?;
        Some(Self { function, writes })
    }

    fn run(&self, window: &mut Window, memory: &mut Memory<'_>) -> Option<usize> {
        let (xs, len) = match memory.as_mut_slice() {
            [] if !self.writes => (std::ptr::null_mut(), 0),
            [memory::Column::Read(xs)] if !self.writes => (xs.as_ptr().cast_mut(), xs.len()),
            [memory::Column::Write(xs)] => (xs.as_mut_ptr(), xs.len()),
            _ => return None,
        };
        let ptr = self.function.pointer()?;
        // SAFETY: compile emits five 64-bit arguments and a 64-bit
        // prefix length. Every static bank offset is checked at build
        // time. Every data address is dominated by an unsigned test
        // against the length of this live slice. The generated code
        // has no store to a Read slice, including on a failed path.
        // No reference or code pointer escapes this synchronous call.
        let entry = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        let done = unsafe { entry(window.slots.as_mut_ptr(), window.first, window.len, xs, len) };
        Some(done)
    }
}

fn compile<const TRACE: bool>(module: &mut JITModule, plan: &Plan) -> Option<FuncId> {
    let target = module.target_config();
    if target.pointer_type() != I64 {
        return None;
    }
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params.extend([I64; 5].map(AbiParam::new));
    sig.returns.push(AbiParam::new(I64));
    let id = module
        .declare_function("yu_local", Linkage::Local, sig)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut context = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut context);
    let entry = f.create_block();
    let head = f.create_block();
    let body = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let [bank, first, count, data, len] = *f.block_params(entry).first_chunk::<5>()?;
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
    if TRACE {
        carried.push(PRIMITIVES);
        args.push(zero.into());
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
    let loop_body = Body {
        head,
        done,
        pos,
        data,
        len,
        carried: &carried,
    };
    loop_body.emit(&mut f, plan, slots)?;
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
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(id, &mut ctx).ok()?;
    module.finalize_definitions().ok()?;
    Some(id)
}

type Registers = [Option<Reg>; real::SLOTS];

struct Body<'a> {
    head: Block,
    done: Block,
    pos: Reg,
    data: Reg,
    len: Reg,
    carried: &'a [Slot],
}

impl Body<'_> {
    fn checked(&self, f: &mut FunctionBuilder, index: Reg) -> Reg {
        let bad = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, index, self.len);
        emit::reject(f, self.done, bad);
        address(f, self.data, index)
    }

    // Lowering lays out each branch as two closed subtrees. The
    // pending alternatives share exactly the values before the split.
    fn emit(&self, f: &mut FunctionBuilder, plan: &Plan, mut slots: Registers) -> Option<()> {
        let mut pending = Vec::new();
        for (pc, &op) in plan.code.iter().enumerate() {
            let reg = |s: Slot| slots[s as usize];
            match op {
                Op::Binary(dst, op, x, y) => {
                    slots[dst as usize] = Some(emit::integer(f, self.done, op, reg(x)?, reg(y)?)?);
                }
                Op::Division(dst, op, x, y) => {
                    slots[dst as usize] = Some(emit::divide(f, self.done, op, reg(x)?, reg(y)?));
                }
                Op::Not(dst, x) => slots[dst as usize] = Some(f.ins().bxor_imm_u(reg(x)?, 1)),
                Op::CompareReal(..) => return None,
                Op::Lookup(dst, _, i) => {
                    let at = self.checked(f, reg(i)?);
                    slots[dst as usize] = Some(f.ins().load(I64, MemFlagsData::new(), at, 0));
                }
                Op::Unless(c, target) => {
                    let yes = f.create_block();
                    let no = f.create_block();
                    let take = f.ins().icmp_imm_s(IntCC::NotEqual, reg(c)?, 0);
                    f.ins().brif(take, yes, &[], no, &[]);
                    pending.push((target as usize, no, slots));
                    f.switch_to_block(yes);
                }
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
        args.push(BlockArg::from(f.ins().iadd_imm_s(self.pos, 1)));
        for &slot in self.carried {
            let value = if slot == PRIMITIVES {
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
        if let Some((_, i, x)) = exit.indexed {
            let at = self.checked(f, slots[i as usize]?);
            // No guard or effect can intervene between this store and
            // the publication of the next iteration's scalar values.
            f.ins()
                .store(MemFlagsData::new(), slots[x as usize]?, at, 0);
        }
        f.ins().jump(self.head, &args);
        Some(())
    }
}
