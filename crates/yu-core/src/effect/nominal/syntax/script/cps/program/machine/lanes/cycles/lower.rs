//! Lower every reachable arm or decline the site. Only pure paths
//! enter the graph. When a child needs a return, the stack belongs
//! exclusively to this attempt and failure abandons it entirely.
use super::*;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, UserFuncName, Value as Reg,
    condcodes::IntCC, immediates::Ieee64, types::I64,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Linkage, Module};
use native::emit;
mod stack;
use stack::Stack;

#[derive(Clone, Copy)]
struct Cursor {
    remaining: Reg,
    top: Option<Reg>,
}

pub(super) fn compile(
    module: &mut JITModule,
    p: &Program,
    constants: &[V],
    site: &Site,
) -> Option<FuncId> {
    let target = module.target_config();
    if target.pointer_type() != I64 || !(2..=MAX_ARGS).contains(&site.kinds.len()) {
        return None;
    }
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let id = module
        .declare_function("yu_cycle", Linkage::Local, sig)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut context = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut context);
    let entry = f.create_block();
    let head = f.create_block();
    let fail = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let bank = f.block_params(entry)[0];
    let remaining = f.append_block_param(head, I64);
    let mut initial = vec![BlockArg::from(f.ins().iconst(I64, 1 << 20))];
    let (stack, top) = if site.nested {
        let (stack, top) = Stack::new(&mut f, bank, head, &mut initial);
        (Some(stack), Some(top))
    } else {
        (None, None)
    };
    let mut params = Vec::with_capacity(site.kinds.len());
    for (i, &kind) in site.kinds.iter().enumerate() {
        let x = f
            .ins()
            .load(kind.ty(), MemFlagsData::new(), bank, (8 * i) as i32);
        initial.push(x.into());
        params.push(Val(kind, f.append_block_param(head, kind.ty())));
    }
    f.ins().jump(head, &initial);
    f.switch_to_block(head);
    let exhausted = f.ins().icmp_imm_s(IntCC::Equal, remaining, 0);
    emit::reject(&mut f, fail, exhausted);
    let mut tree = Tree {
        p,
        constants,
        site,
        bank,
        head,
        fail,
        stack,
        budget: 96,
        returns: 0,
        edges: 0,
    };
    tree.path(
        &mut f,
        p.functions[site.id as usize].pc,
        params.clone(),
        Cursor { remaining, top },
        0,
    )?;
    if tree.returns == 0 || (!site.nested && tree.edges == 0) {
        return None;
    }
    if let Some(stack) = tree.stack {
        stack.finish(&mut f, bank)?;
    }
    f.switch_to_block(fail);
    if !site.nested {
        for (i, Val(_, x)) in params.into_iter().enumerate() {
            f.ins().store(MemFlagsData::new(), x, bank, (8 * i) as i32);
        }
    }
    let resume = f.ins().iconst(I64, 0);
    f.ins().return_(&[resume]);
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(id, &mut ctx).ok()?;
    module.finalize_definitions().ok()?;
    Some(id)
}

#[derive(Clone, Copy)]
struct Val(Kind, Reg);

struct Tree<'a> {
    p: &'a Program,
    constants: &'a [V],
    site: &'a Site,
    bank: Reg,
    head: Block,
    fail: Block,
    stack: Option<Stack>,
    budget: usize,
    returns: usize,
    edges: usize,
}

impl Tree<'_> {
    // Slot zero is the bare function, never a number. Rejoining paths
    // may be copied, so charge every visit against one shared budget.
    fn path(
        &mut self,
        f: &mut FunctionBuilder,
        mut pc: usize,
        mut slots: Vec<Val>,
        mut cursor: Cursor,
        depth: usize,
    ) -> Option<()> {
        if depth > 8 {
            return None;
        }
        loop {
            self.budget = self.budget.checked_sub(1)?;
            let read = |f: &mut FunctionBuilder, src| match src {
                Src::Local(i) | Src::Take(i) => slots.get(i.checked_sub(1)? as usize).copied(),
                Src::Small(i) => Some(Val(Kind::Int, f.ins().iconst(I64, i64::from(i)))),
                Src::Bit(b) => Some(Val(Kind::Bit, f.ins().iconst(I64, i64::from(b)))),
                Src::Const(i) => Some(match *self.constants.get(i as usize)? {
                    V::Small(n) => Val(Kind::Int, f.ins().iconst(I64, n)),
                    V::Bit(b) => Val(Kind::Bit, f.ins().iconst(I64, i64::from(b))),
                    V::Float(bits) => Val(Kind::Real, f.ins().f64const(Ieee64::with_bits(bits))),
                    _ => return None,
                }),
                _ => None,
            };
            let (dst, value) = match *self.p.code.get(pc)? {
                Instr::Binary(dst, op, x, y) => {
                    let (Val(a, x), Val(b, y)) = (read(f, x)?, read(f, y)?);
                    let result = match (a, b) {
                        (Kind::Int, Kind::Int) => emit::integer(f, self.fail, op, x, y)?,
                        (Kind::Real, Kind::Real) => emit::float(f, op, x, y, true),
                        _ => return None,
                    };
                    let kind = match op {
                        Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq => Kind::Bit,
                        _ => a,
                    };
                    (dst, Val(kind, result))
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    // The current root is the function id, never SCALAR.
                    let kind = real::IntegerDivision::primitive(op)?;
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let (Val(Kind::Int, x), Val(Kind::Int, y)) = (read(f, x)?, read(f, y)?) else {
                        return None;
                    };
                    (dst, Val(Kind::Int, emit::divide(f, self.fail, kind, x, y)))
                }
                Instr::Cast(dst, x, id) => {
                    let value = read(f, x)?;
                    let Shape::Number(base) = self.p.conversions[id as usize] else {
                        return None;
                    };
                    if base != value.0.base() {
                        return None;
                    }
                    (dst, value)
                }
                Instr::Widen(dst, x, Src::Minimum(Base::Float), _) => {
                    let value @ Val(Kind::Real, _) = read(f, x)? else {
                        return None;
                    };
                    (dst, value)
                }
                Instr::Not(dst, x) => {
                    let Val(Kind::Bit, b) = read(f, x)? else {
                        return None;
                    };
                    (dst, Val(Kind::Bit, f.ins().bxor_imm_u(b, 1)))
                }
                Instr::Copy(dst, x) => (dst, read(f, x)?),
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Unless(x, to) if to > pc => {
                    let Val(Kind::Bit, b) = read(f, x)? else {
                        return None;
                    };
                    let yes = f.create_block();
                    let no = f.create_block();
                    f.ins().brif(b, yes, &[], no, &[]);
                    f.switch_to_block(yes);
                    self.path(f, pc + 1, slots.clone(), cursor, depth + 1)?;
                    f.switch_to_block(no);
                    return self.path(f, to, slots, cursor, depth + 1);
                }
                Instr::Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    tail,
                    edge,
                } if id == self.site.id && args.count as usize == self.site.kinds.len() => {
                    let mut values = SmallVec::<[BlockArg; MAX_ARGS]>::new();
                    for (&src, &target) in args.slice(self.p).iter().zip(&self.site.kinds) {
                        let Val(kind, value) = read(f, src)?;
                        if kind != target {
                            return None;
                        }
                        values.push(value.into());
                    }
                    let mut next = vec![BlockArg::from(f.ins().iadd_imm_s(cursor.remaining, -1))];
                    if tail {
                        if edge != Edge::Ordinary
                            || self.p.functions[id as usize].enter(
                                self.p,
                                id,
                                Some(id),
                                CallMode { tail, edge },
                            ) != (0, id)
                        {
                            return None;
                        }
                        if let Some(top) = cursor.top {
                            next.push(top.into());
                        }
                        // All sources come from the old window, including swaps.
                        next.extend(values);
                        f.ins().jump(self.head, &next);
                        self.edges += 1;
                        return Some(());
                    }
                    let mode = CallMode { tail, edge };
                    if !matches!(edge, Edge::Ordinary | Edge::Invoke)
                        || self.p.functions[id as usize].enter(self.p, id, Some(id), mode)
                            != (1, id)
                    {
                        return None;
                    }
                    let keep = dest.checked_sub(1)? as usize;
                    let prefix = slots.get_mut(..keep)?;
                    let (top, resume) =
                        self.stack
                            .as_mut()?
                            .push(f, self.fail, cursor.top?, prefix)?;
                    next.push(top.into());
                    next.extend(values);
                    f.ins().jump(self.head, &next);
                    let (result, restored) = Stack::restore(f, resume, prefix);
                    cursor = restored;
                    (dest, result)
                }
                Instr::Return(x) => {
                    let value @ Val(kind, result) = read(f, x)?;
                    if let Some(stack) = &self.stack {
                        stack.leave(f, value, cursor)?;
                        self.returns += 1;
                        return Some(());
                    }
                    f.ins().store(MemFlagsData::new(), result, self.bank, 0);
                    let tag = match kind {
                        Kind::Int => 1,
                        Kind::Real => 2,
                        Kind::Bit => 3,
                    };
                    let done = f.ins().iconst(I64, tag);
                    f.ins().return_(&[done]);
                    self.returns += 1;
                    return Some(());
                }
                _ => return None,
            };
            let keep = dst.checked_sub(1)? as usize;
            if keep > slots.len() {
                return None;
            }
            slots.truncate(keep);
            slots.push(value);
            pc += 1;
        }
    }
}
