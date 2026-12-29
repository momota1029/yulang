//! Self calls share the existing stack. A separate tail-recursive
//! scan joins its scalar results at the call site without a frame.
use super::*;

pub(super) enum Flow {
    Tail,
    Continue(Val),
}

pub(super) struct Join {
    block: Block,
    kind: Option<Tag>,
}

impl Join {
    pub(super) fn leave(
        &mut self,
        f: &mut FunctionBuilder,
        value: Val,
        remaining: Reg,
    ) -> Option<()> {
        let Val(kind @ (INT | BIT), x) = value else {
            return None;
        };
        if *self.kind.get_or_insert(kind) != kind {
            return None;
        }
        f.ins().jump(self.block, &[x.into(), remaining.into()]);
        Some(())
    }
}

impl Tree<'_> {
    pub(super) fn call(
        &mut self,
        f: &mut FunctionBuilder,
        id: u32,
        mode: CallMode,
        args: &[Val],
        prefix: &mut [Val],
        cursor: &mut Cursor,
    ) -> Option<Flow> {
        if id != self.site.id {
            if mode.tail
                || mode.edge != Edge::Ordinary
                || self.stack.is_none()
                || !self.site.kinds.contains(&Tag::List)
            {
                return None;
            }
            return self.scan(f, id, args, cursor).map(Flow::Continue);
        }
        if args.len() != self.site.kinds.len() {
            return None;
        }

        let mut values = SmallVec::<[BlockArg; MAX_ARGS]>::new();
        let mut pair = None;
        for (&Val(kind, value), &target) in args.iter().zip(&self.site.kinds) {
            if kind == target {
                values.push(value.into());
            } else if let (Tag::Prepend(rest), Tag::List) = (kind, target) {
                // Only a fresh child can borrow its caller's new pair.
                if mode.tail || pair.replace((value, rest)).is_some() {
                    return None;
                }
                values.push(Stack::link(f, self.bank, cursor.top?).into());
            } else {
                return None;
            }
        }
        let mut next = vec![BlockArg::from(f.ins().iadd_imm_s(cursor.remaining, -1))];
        let entry = self.p.functions[id as usize].enter(self.p, id, Some(id), mode);
        if mode.tail {
            if mode.edge != Edge::Ordinary || entry != (0, id) {
                return None;
            }
            if let Some(top) = cursor.top {
                next.push(top.into());
            }
            // All sources come from the old window, including swaps.
            next.extend(values);
            f.ins().jump(self.head, &next);
            self.edges += 1;
            return Some(Flow::Tail);
        }
        if !matches!(mode.edge, Edge::Ordinary | Edge::Invoke) || entry != (1, id) {
            return None;
        }
        let (top, resume) = self
            .stack
            .as_mut()?
            .push(f, self.fail, cursor.top?, prefix, pair)?;
        next.push(top.into());
        next.extend(values);
        f.ins().jump(self.head, &next);
        let (result, restored) = Stack::restore(f, resume, prefix);
        *cursor = restored;
        Some(Flow::Continue(result))
    }

    fn scan(
        &mut self,
        f: &mut FunctionBuilder,
        id: u32,
        args: &[Val],
        cursor: &mut Cursor,
    ) -> Option<Val> {
        let fun = self.p.functions.get(id as usize)?;
        if !lists::closed(fun)
            || fun.arity != args.len()
            || fun.enter(self.p, id, Some(self.site.id), CallMode::default()) != (0, id)
            || !args.iter().any(|v| v.0 == Tag::List)
            || !args.iter().all(|v| matches!(v.0, INT | Tag::List))
        {
            return None;
        }
        let callee = Callee {
            p: self.p,
            constants: self.constants,
            bank: self.bank,
            fail: self.fail,
            limit: self.limit,
            budget: self.budget,
        };
        let (result, budget, _) = callee.inline(f, id, args, cursor)?;
        self.budget = budget;
        Some(result)
    }
}

// The caller checks the entry, argument representations and depth.
// Both list scans and range reductions share the same fuel protocol.
pub(super) struct Callee<'a> {
    pub(super) p: &'a Program,
    pub(super) constants: &'a [V],
    pub(super) bank: Reg,
    pub(super) fail: Block,
    pub(super) limit: Block,
    pub(super) budget: usize,
}

impl Callee<'_> {
    pub(super) fn inline(
        &self,
        f: &mut FunctionBuilder,
        id: u32,
        args: &[Val],
        cursor: &mut Cursor,
    ) -> Option<(Val, usize, usize)> {
        let fun = self.p.functions.get(id as usize)?;
        let target = Target {
            id,
            kinds: args.iter().map(|v| v.0).collect(),
            nested: false,
        };
        let head = f.create_block();
        let remaining = f.append_block_param(head, I64);
        let mut values = vec![BlockArg::from(f.ins().iadd_imm_s(cursor.remaining, -1))];
        let mut params = Vec::with_capacity(args.len());
        for &Val(kind, x) in args {
            values.push(x.into());
            params.push(Val(kind, f.append_block_param(head, kind.ty())));
        }
        f.ins().jump(head, &values);
        f.switch_to_block(head);
        let empty = f.ins().icmp_imm_s(IntCC::Equal, remaining, 0);
        emit::reject(f, self.limit, empty);
        let block = f.create_block();
        let result = f.append_block_param(block, I64);
        let left = f.append_block_param(block, I64);
        // The child has no stack. It can only return to this block or
        // run another iteration at its own header, using the same fuel.
        let mut child = Tree {
            p: self.p,
            constants: self.constants,
            site: &target,
            bank: self.bank,
            head,
            fail: self.fail,
            limit: self.limit,
            stack: None,
            join: Some(Join { block, kind: None }),
            budget: self.budget,
            returns: 0,
            edges: 0,
        };
        child.path(
            f,
            fun.pc,
            params,
            Cursor {
                remaining,
                top: None,
            },
            0,
            None,
        )?;
        let kind = child.join?.kind?;
        f.switch_to_block(block);
        cursor.remaining = left;
        Some((Val(kind, result), child.budget, child.edges))
    }
}
