//! Emit a complete counted loop from the same SSA definitions as the
//! portable evaluator. Normal completion and an early handler return
//! have separate result areas. A guard failure writes neither.
use super::super::lanes::{
    self,
    native::{Function, emit},
};
use super::{Bindings, Id, Kind, Op, Outcome, Plan};
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, Value as Reg,
    condcodes::IntCC,
    types::{F64, I64},
};
use cranelift_frontend::FunctionBuilder;

mod cache;
mod inner;
mod memory;
mod mutable;
pub(super) use cache::{Executable, Heat, THRESHOLD};

impl Executable {
    pub(super) fn run(
        &self,
        start: i64,
        len: usize,
        args: &mut Bindings,
        mapped: &mut [i64],
    ) -> Option<Outcome> {
        let Bindings {
            inputs,
            state,
            columns,
            memory: buffers,
        } = args;
        if mapped.len() != len.checked_mul(self.plan.mapped.len())?
            || buffers.len() != self.plan.memory
            || inputs.len() != self.inputs
            || state.len() != self.plan.outputs.len()
            || !(1..=lanes::MAX_CELLS).contains(&len)
        {
            return None;
        }
        start.checked_add((len - 1) as i64)?;
        let table = memory::bind(&self.layouts, columns)?;
        let ptr = self.function.pointer()?;
        type Entry = unsafe extern "C" fn(
            i64,
            usize,
            *const i64,
            *mut i64,
            *mut i64,
            *const memory::Buffer,
            *mut i64,
            *mut mutable::Descriptor,
        ) -> i64;
        let mut stop = [0i64; 4];
        // SAFETY: compile requires a 64-bit target, emits eight I64 arguments
        // and an I64 return value with the native ABI. Offsets into
        // inputs, state and the descriptor table are checked at compile
        // time against the same layouts and lengths verified here.
        // memory::bind borrows only live, immutable slices. Every read
        // checks the visible bound, and range code uses no data pointer.
        // State, the four stop words and the private map output are
        // disjoint from each other and from all inputs. Each output store
        // uses pos < len, a checked width in 1..=16 and a field < width.
        // Zero width emits no stores. The length check above accounts
        // for exactly the rows of this call, even after a prefix.
        // mutable::invoke supplies plan.memory disjoint descriptors and
        // live, fully initialized private vectors for this synchronous call.
        // Each mutable access checks its unsigned index against the current
        // length. Only a checked push below the vector limit increases it.
        // Neither descriptor nor data pointers escape.
        let call = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        let status = mutable::invoke(buffers, |arrays| unsafe {
            call(
                start,
                len,
                inputs.as_ptr(),
                state.as_mut_ptr(),
                stop.as_mut_ptr(),
                table.as_ptr(),
                mapped.as_mut_ptr(),
                arrays,
            )
        })?;
        match status {
            1 => Some(Outcome::Done),
            2 => {
                let [iter, count, value, installs] = stop;
                Some(Outcome::Stopped {
                    iter: iter as usize,
                    count,
                    value,
                    installs: installs as usize,
                })
            }
            3 => Some(Outcome::Break {
                iter: stop[0] as usize,
                installs: stop[1] as usize,
            }),
            _ => None,
        }
    }
}

fn offset(slot: usize) -> Option<i32> {
    i32::try_from(slot.checked_mul(8)?).ok()
}

fn compile(
    f: &mut FunctionBuilder,
    plan: &Plan,
    inputs: usize,
    layouts: &[memory::Layout],
) -> Option<&'static str> {
    let sig = &mut f.func.signature;
    sig.params.extend([AbiParam::new(I64); 8]);
    sig.returns.push(AbiParam::new(I64));
    let entry = f.create_block();
    let header = f.create_block();
    let fail = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let &[start, len, env, dst, stop, table, mapped, buffers] = f.block_params(entry) else {
        return None;
    };
    let columns = memory::inputs(f, table, layouts)?;
    let arrays = mutable::arrays(f, buffers, plan.memory)?;
    let zero = f.ins().iconst(I64, 0);
    let mut args: Vec<BlockArg> = vec![zero.into()];
    let pos = f.append_block_param(header, I64);
    for i in 0..plan.outputs.len() {
        f.append_block_param(header, I64);
        args.push(
            f.ins()
                .load(I64, MemFlagsData::new(), dst, offset(i)?)
                .into(),
        );
    }
    // Captures and loop parameters dominate both arms. A cell first read
    // on one path may supply the unchanged value on the other path.
    let mut values = vec![None; plan.nodes.len()];
    for (node, value) in plan.nodes.iter().zip(&mut values) {
        *value = Some(match node.op {
            Op::State(i) => *f.block_params(header).get(i.checked_add(1)?)?,
            Op::Constant(bits) => f.ins().iconst(I64, bits),
            Op::Input(i) if i < inputs => f.ins().load(I64, MemFlagsData::new(), env, offset(i)?),
            Op::Input(_) => return None,
            _ => continue,
        });
    }
    f.ins().jump(header, &args);
    f.switch_to_block(header);
    let index = f.ins().iadd(start, pos);
    body(
        f,
        plan,
        &mut values,
        &columns,
        &arrays,
        Iteration {
            header,
            dst,
            index,
            pos,
            stop,
            fail,
        },
    )?;
    let width = plan.mapped.len();
    if width != 0 {
        if width > 16 {
            return None;
        }
        let bytes = f.ins().imul_imm_s(pos, i64::from(offset(width)?));
        let row = f.ins().iadd(mapped, bytes);
        for (j, &id) in plan.mapped.iter().enumerate() {
            f.ins()
                .store(MemFlagsData::new(), (*values.get(id)?)?, row, offset(j)?);
        }
    }
    let next = f.ins().iadd_imm_s(pos, 1);
    let more = f.ins().icmp(IntCC::UnsignedLessThan, next, len);
    args[0] = next.into();
    for (dst, &id) in args[1..].iter_mut().zip(&plan.outputs) {
        *dst = (*values.get(id)?)?.into();
    }
    f.ins().brif(more, header, &args, done, &[]);
    f.switch_to_block(done);
    for (i, &id) in plan.outputs.iter().enumerate() {
        f.ins()
            .store(MemFlagsData::new(), values[id]?, dst, offset(i)?);
    }
    let one = f.ins().iconst(I64, 1);
    f.ins().return_(&[one]);
    f.switch_to_block(fail);
    f.ins().return_(&[zero]);
    Some("yu_ssa")
}

struct Split {
    test: Id,
    otherwise: Block,
    join: Block,
    alternate: usize,
    end: usize,
}

impl Split {
    // Constants for lengths and padding are bound at function entry.
    // They can be introduced while merging fields, between parameters.
    fn parameters(&self, plan: &Plan) -> impl Iterator<Item = (Id, Id, Id, Id)> {
        plan.nodes
            .iter()
            .enumerate()
            .skip(self.end + 1)
            .take_while(|(_, n)| matches!(n.op, Op::Phi(..) | Op::Constant(_)))
            .filter_map(|(i, n)| match n.op {
                Op::Phi(test, yes, no) => Some((i, test, yes, no)),
                _ => None,
            })
    }
}

struct Iteration {
    header: Block,
    dst: Reg,
    index: Reg,
    pos: Reg,
    stop: Reg,
    fail: Block,
}

fn body(
    f: &mut FunctionBuilder,
    plan: &Plan,
    values: &mut [Option<Reg>],
    columns: &[memory::Input],
    arrays: &[mutable::Array],
    iter: Iteration,
) -> Option<()> {
    let Iteration {
        header,
        dst,
        index,
        pos,
        stop,
        fail,
    } = iter;
    let mut stack = Vec::new();
    let mut cycle = None;
    let mut args = Vec::<BlockArg>::new();
    let mut pc = 0;
    while pc < plan.nodes.len() {
        let id = pc;
        pc += 1;
        let node = plan.nodes[id];
        let reg = |i: Id| values.get(i).copied().flatten();
        values[id] = Some(match node.op {
            Op::Constant(_) | Op::Input(_) | Op::State(_) => continue,
            Op::Index => index,
            Op::Header(width) => {
                if cycle.is_some() {
                    return None;
                }
                cycle = Some(inner::Cycle::begin(f, plan, id, width, values)?);
                pc += width;
                continue;
            }
            Op::Parameter(_) => return None,
            Op::Repeat(test, again, back) => {
                cycle.as_mut()?.branch(f, reg(test)?, again, back)?;
                continue;
            }
            Op::Argument(x) => reg(x)?,
            Op::Back(header) => {
                cycle.take()?.finish(f, header, id, values, fail)?;
                continue;
            }
            Op::Read(c, x) => columns.get(c)?.read(f, fail, reg(x)?, node.kind)?,
            Op::Peek(c, i) => arrays.get(c)?.peek(f, fail, reg(i)?),
            Op::Size(c) => arrays.get(c)?.size(f),
            Op::Write(c, i, x) => {
                arrays.get(c)?.write(f, fail, reg(i)?, reg(x)?);
                continue;
            }
            Op::Push(c, x) => {
                arrays.get(c)?.push(f, fail, reg(x)?);
                continue;
            }
            Op::BreakIf(test, installs) => {
                // This guard precedes any updates of this iteration.
                // The header still holds exactly the last completed state.
                let exit = f.create_block();
                let step = f.create_block();
                f.ins().brif(reg(test)?, exit, &[], step, &[]);
                f.switch_to_block(exit);
                for i in 0..plan.outputs.len() {
                    let value = f.block_params(header)[i + 1];
                    f.ins().store(MemFlagsData::new(), value, dst, offset(i)?);
                }
                let count = f.ins().iconst(I64, i64::try_from(installs).ok()?);
                f.ins().store(MemFlagsData::new(), pos, stop, 0);
                f.ins().store(MemFlagsData::new(), count, stop, 8);
                let status = f.ins().iconst(I64, 3);
                f.ins().return_(&[status]);
                f.switch_to_block(step);
                continue;
            }
            Op::Not(x) => f.ins().bxor_imm_u(reg(x)?, 1),
            Op::Require(x) => {
                let bad = f.ins().icmp_imm_s(IntCC::Equal, reg(x)?, 0);
                emit::reject(f, fail, bad);
                continue;
            }
            Op::ToFloat(x) => {
                let y = emit::exact_float(f, fail, reg(x)?);
                f.ins().bitcast(I64, MemFlagsData::new(), y)
            }
            Op::Divide(op, x, y) => emit::divide(f, fail, op, reg(x)?, reg(y)?),
            Op::Binary(op, x, y) => {
                let (a, b) = (reg(x)?, reg(y)?);
                if plan.nodes[x].kind == Kind::Real {
                    let a = f.ins().bitcast(F64, MemFlagsData::new(), a);
                    let b = f.ins().bitcast(F64, MemFlagsData::new(), b);
                    let real = node.kind == Kind::Real;
                    let v = emit::float(f, op, a, b, real);
                    if real {
                        f.ins().bitcast(I64, MemFlagsData::new(), v)
                    } else {
                        v
                    }
                } else {
                    emit::integer(f, fail, op, a, b)?
                }
            }
            Op::Stop {
                value,
                count,
                installs,
            } => {
                // Exactly one arm can end early. The other arm's
                // definitions dominate the join without block parameters.
                let split: &Split = stack.last()?;
                let other = if pc == split.alternate {
                    split.end
                } else if pc == split.end {
                    split.alternate
                } else {
                    return None;
                };
                if matches!(plan.nodes[other - 1].op, Op::Stop { .. })
                    || split.parameters(plan).next().is_some()
                {
                    return None;
                }
                let installs = f.ins().iconst(I64, i64::try_from(installs).ok()?);
                let words = [pos, reg(count)?, reg(value)?, installs];
                for (i, word) in words.into_iter().enumerate() {
                    f.ins().store(MemFlagsData::new(), word, stop, offset(i)?);
                }
                let status = f.ins().iconst(I64, 2);
                f.ins().return_(&[status]);
                continue;
            }
            Op::If(test, alternate) => {
                let Op::Else(end) = plan.nodes.get(alternate)?.op else {
                    return None;
                };
                if alternate < pc || end <= alternate || !matches!(plan.nodes.get(end)?.op, Op::End)
                {
                    return None;
                }
                let yes = f.create_block();
                let otherwise = f.create_block();
                let join = f.create_block();
                stack.push(Split {
                    test,
                    otherwise,
                    join,
                    alternate,
                    end,
                });
                f.ins().brif(reg(test)?, yes, &[], otherwise, &[]);
                f.switch_to_block(yes);
                continue;
            }
            Op::Else(_) | Op::End => {
                let split = stack.last()?;
                let left = matches!(node.op, Op::Else(_));
                if id != (if left { split.alternate } else { split.end }) {
                    return None;
                }
                // Emit only the values of this incoming edge. In particular,
                // an overflow check in the untaken arm is never executed.
                args.clear();
                for (_, test, yes, no) in split.parameters(plan) {
                    if test != split.test {
                        return None;
                    }
                    if left {
                        f.append_block_param(split.join, I64);
                    }
                    args.push(reg(if left { yes } else { no })?.into());
                }
                if !matches!(plan.nodes[id - 1].op, Op::Stop { .. }) {
                    f.ins().jump(split.join, &args);
                }
                if left {
                    f.switch_to_block(split.otherwise);
                } else {
                    f.switch_to_block(split.join);
                    for ((index, ..), &param) in
                        split.parameters(plan).zip(f.block_params(split.join))
                    {
                        values[index] = Some(param);
                        pc = index + 1;
                    }
                    stack.pop();
                }
                continue;
            }
            Op::Phi(..) => return None,
        });
    }
    (stack.is_empty() && cycle.is_none()).then_some(())
}
