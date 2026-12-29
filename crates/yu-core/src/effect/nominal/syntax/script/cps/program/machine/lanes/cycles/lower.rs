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
mod calls;
mod range;
pub(super) use range::reduce;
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
    let target = Target {
        id: site.id,
        kinds: site.kinds.iter().copied().map(Tag::Scalar).collect(),
        nested: site.nested,
    };
    generate(module, p, constants, &target)
}

pub(super) fn list(
    module: &mut JITModule,
    p: &Program,
    constants: &[V],
    id: u32,
    list: usize,
    nested: bool,
) -> Option<FuncId> {
    let mut kinds = SmallVec::from_elem(INT, p.functions[id as usize].arity);
    *kinds.get_mut(list)? = Tag::List;
    generate(module, p, constants, &Target { id, kinds, nested })
}

struct Target {
    id: u32,
    kinds: SmallVec<[Tag; MAX_ARGS]>,
    nested: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    Scalar(Kind),
    // The reference is never a source-level integer, even at zero.
    List,
    // A singleton or a deferred pair. Its registers may never be
    // treated as an actual link until a checked frame owns the pair.
    Single,
    Prepend(Reg),
}

const INT: Tag = Tag::Scalar(Kind::Int);
const BIT: Tag = Tag::Scalar(Kind::Bit);
const REAL: Tag = Tag::Scalar(Kind::Real);

impl Tag {
    fn ty(self) -> cranelift_codegen::ir::Type {
        match self {
            Tag::Scalar(k) => k.ty(),
            Tag::List | Tag::Single | Tag::Prepend(_) => I64,
        }
    }
}

fn generate(module: &mut JITModule, p: &Program, constants: &[V], site: &Target) -> Option<FuncId> {
    let target = module.target_config();
    if target.pointer_type() != I64 || !(1..=MAX_ARGS).contains(&site.kinds.len()) {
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
    let limit = if site.nested && site.kinds.contains(&Tag::List) {
        f.create_block()
    } else {
        fail
    };
    emit::reject(&mut f, limit, exhausted);
    let mut tree = Tree {
        p,
        constants,
        site,
        bank,
        head,
        fail,
        limit,
        stack,
        join: None,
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
    if limit != fail {
        f.switch_to_block(limit);
        let status = f.ins().iconst(I64, lists::EXHAUSTED);
        f.ins().return_(&[status]);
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
struct Val(Tag, Reg);

struct Tree<'a> {
    p: &'a Program,
    constants: &'a [V],
    site: &'a Target,
    bank: Reg,
    head: Block,
    fail: Block,
    limit: Block,
    stack: Option<Stack>,
    join: Option<calls::Join>,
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
                Src::Small(i) => Some(Val(INT, f.ins().iconst(I64, i64::from(i)))),
                Src::Bit(b) => Some(Val(BIT, f.ins().iconst(I64, i64::from(b)))),
                Src::Const(i) => Some(match *self.constants.get(i as usize)? {
                    V::Small(n) => Val(INT, f.ins().iconst(I64, n)),
                    V::Bit(b) => Val(BIT, f.ins().iconst(I64, i64::from(b))),
                    V::Float(bits) => Val(REAL, f.ins().f64const(Ieee64::with_bits(bits))),
                    _ => return None,
                }),
                _ => None,
            };
            let (dst, value) = match *self.p.code.get(pc)? {
                Instr::Build(dst, index)
                    if self.stack.is_some() && self.site.kinds.contains(&Tag::List) =>
                {
                    let Product::List(items) = self.p.products.get(index as usize)? else {
                        return None;
                    };
                    let &[(x, false)] = items.as_slice() else {
                        return None;
                    };
                    let Val(INT, x) = read(f, x)? else {
                        return None;
                    };
                    (dst, Val(Tag::Single, x))
                }
                Instr::Binary(dst, op, x, y) => {
                    let (Val(a, x), Val(b, y)) = (read(f, x)?, read(f, y)?);
                    if (a, b) == (Tag::Single, Tag::List) && matches!(op, Arithmetic::Add) {
                        (dst, Val(Tag::Prepend(y), x))
                    } else {
                        let result = match (a, b) {
                            (INT, INT) => emit::integer(f, self.fail, op, x, y)?,
                            // DiscreteExit.same. A private tail loop returns
                            // through Join::leave (integer or bit) or discards
                            // the whole attempt. No operation there can read
                            // NaN payload bits. A standalone loop may return
                            // real values or export its registers on failure.
                            (REAL, REAL) => emit::float(f, op, x, y, self.join.is_none()),
                            _ => return None,
                        };
                        let kind = match op {
                            Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq => BIT,
                            _ => a,
                        };
                        (dst, Val(kind, result))
                    }
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    // The current root is the function id, never SCALAR.
                    let kind = real::IntegerDivision::primitive(op)?;
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let Val(INT, x) = read(f, x)? else {
                        return None;
                    };
                    let mask = if kind == real::IntegerDivision::Remainder {
                        let constant = match y {
                            Src::Small(d) => Some(i64::from(d)),
                            Src::Const(i) => match self.constants.get(i as usize)? {
                                V::Small(d) => Some(*d),
                                _ => None,
                            },
                            _ => None,
                        };
                        constant.and_then(|d| remainder_mask(d, dst, self.p.code.get(pc + 1)?))
                    } else {
                        None
                    };
                    let value = if let Some(mask) = mask {
                        let m = f.ins().iconst(I64, mask);
                        f.ins().band(x, m)
                    } else {
                        let Val(INT, y) = read(f, y)? else {
                            return None;
                        };
                        emit::divide(f, self.fail, kind, x, y)
                    };
                    (dst, Val(INT, value))
                }
                Instr::Cast(dst, x, id) => {
                    let value = read(f, x)?;
                    let Shape::Number(base) = self.p.conversions[id as usize] else {
                        return None;
                    };
                    if !matches!(value.0, Tag::Scalar(k) if base == k.base()) {
                        return None;
                    }
                    (dst, value)
                }
                Instr::Widen(dst, x, Src::Minimum(Base::Float), _) => {
                    let value @ Val(REAL, _) = read(f, x)? else {
                        return None;
                    };
                    (dst, value)
                }
                Instr::Not(dst, x) => {
                    let Val(BIT, b) = read(f, x)? else {
                        return None;
                    };
                    (dst, Val(BIT, f.ins().bxor_imm_u(b, 1)))
                }
                Instr::Copy(dst, x) => (dst, read(f, x)?),
                Instr::ListCase(dst, src @ Src::Local(_), ListTest::Exact(0), miss)
                    if miss > pc
                        && matches!(self.p.code.get(miss),
                        Some(&Instr::ListCase(d,x,ListTest::HeadTail,_)) if d == dst && x == src) =>
                {
                    let Val(Tag::List, link) = read(f, src)? else {
                        return None;
                    };
                    let keep = dst.checked_sub(1)? as usize;
                    if keep > slots.len() {
                        return None;
                    }
                    slots.truncate(keep);
                    let nonempty = f.create_block();
                    let empty = f.create_block();
                    f.ins().brif(link, nonempty, &[], empty, &[]);
                    f.switch_to_block(empty);
                    self.path(f, pc + 1, slots.clone(), cursor, depth + 1)?;
                    f.switch_to_block(nonempty);
                    // MORE must exit before any address calculation.
                    let unread = f.ins().icmp_imm_s(IntCC::SignedLessThan, link, 0);
                    emit::reject(f, self.fail, unread);
                    // Spine.split. Only the nonempty arm dereferences
                    // the checked pair. The suffix is another link.
                    let end = f.ins().iadd(self.bank, link);
                    slots.push(Val(INT, f.ins().load(I64, MemFlagsData::new(), end, -16)));
                    slots.push(Val(
                        Tag::List,
                        f.ins().load(I64, MemFlagsData::new(), end, -8),
                    ));
                    return self.path(f, miss + 1, slots, cursor, depth + 1);
                }
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Unless(x, to) if to > pc => {
                    let Val(BIT, b) = read(f, x)? else {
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
                } if args.count as usize <= MAX_ARGS => {
                    let values = args
                        .slice(self.p)
                        .iter()
                        .map(|&src| read(f, src))
                        .collect::<Option<SmallVec<[Val; MAX_ARGS]>>>()?;
                    let keep = if tail {
                        0
                    } else {
                        dest.checked_sub(1)? as usize
                    };
                    let prefix = slots.get_mut(..keep)?;
                    match self.call(f, id, CallMode { tail, edge }, &values, prefix, &mut cursor)? {
                        calls::Flow::Tail => return Some(()),
                        calls::Flow::Continue(result) => (dest, result),
                    }
                }
                Instr::Return(x) => {
                    let value @ Val(kind, result) = read(f, x)?;
                    if let Some(join) = &mut self.join {
                        return join.leave(f, value, cursor.remaining);
                    }
                    if let Some(stack) = &self.stack {
                        stack.leave(f, value, cursor)?;
                        self.returns += 1;
                        return Some(());
                    }
                    f.ins().store(MemFlagsData::new(), result, self.bank, 0);
                    let tag = match kind {
                        INT => 1,
                        REAL => 2,
                        BIT => 3,
                        Tag::List | Tag::Single | Tag::Prepend(_) => return None,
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

// RemainderTest.zero. Keep the signed remainder if anything can read
// it beyond the comparison. A distinct jump to the comparison gets
// its own lowering, with the values that reach it on that path.
pub(super) fn remainder_mask(d: i64, dst: u32, next: &Instr) -> Option<i64> {
    let divisor = d.unsigned_abs();
    if divisor <= 1 || !divisor.is_power_of_two() {
        return None;
    }
    match *next {
        Instr::Binary(out, Arithmetic::Eq, Src::Local(x) | Src::Take(x), Src::Small(0))
        | Instr::Binary(out, Arithmetic::Eq, Src::Small(0), Src::Local(x) | Src::Take(x))
            if out == dst && x == dst =>
        {
            Some((divisor - 1) as i64)
        }
        _ => None,
    }
}
