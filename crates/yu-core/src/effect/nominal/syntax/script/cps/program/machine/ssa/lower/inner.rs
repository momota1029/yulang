//! A strict scalar call inside a traversal may have its own data-dependent
//! trip count. Keep the caller's continuation outside this inner loop.
use super::*;

pub(super) struct Tail {
    test: usize,
    again: bool,
    begin: usize,
    call: usize,
    args: Args,
    result: Src,
    send: Option<usize>,
}

impl Tail {
    pub(super) fn recognize(p: &Program, id: u32, mode: CallMode) -> Option<Self> {
        use Instr::*;
        let f = &p.functions[id as usize];
        let [Binary(dst, ..), Unless(Src::Local(x), no), ..] = p.code[f.pc..] else {
            return None;
        };
        let yes = f.pc + 2;
        if dst != x
            || dst as usize != f.arity + 1
            || no <= yes
            || f.arity == 0
            || f.lexical != 0
            || f.records != 0
            || !f.lists.is_empty()
            || mode.edge == Edge::Dispatch
        {
            return None;
        }
        // A shared body starts at its own root. For an open group the
        // self root has the maximum possible charge on a tail transfer.
        let tail = CallMode {
            tail: true,
            edge: Edge::Ordinary,
        };
        if f.enter(p, id, Some(id), tail) != (0, id) {
            return None;
        }
        let (begin, result) = match (p.code.get(yes)?, p.code.get(no)?) {
            (Return(result), _) => (no, *result),
            (_, Return(result)) => (yes, *result),
            _ => return None,
        };
        // A send needs the same checked, linear handler as the enclosing
        // traversal. No nested call can enter the inner loop.
        let mut send = None;
        for (offset, op) in p.code.get(begin..)?.iter().take(32).enumerate() {
            match *op {
                Copy(..) | Binary(..) | Primitive(..) | Cast(..) | Widen(..) | Not(..) => (),
                Send(_, key, _) if *send.get_or_insert(key) == key => (),
                Call {
                    function: Src::Function(target),
                    args,
                    tail: true,
                    edge: Edge::Ordinary,
                    ..
                } if target == id && args.count as usize == f.arity => {
                    return Some(Self {
                        test: f.pc,
                        again: begin == yes,
                        begin,
                        call: begin + offset,
                        args,
                        result,
                        send,
                    });
                }
                _ => return None,
            }
        }
        None
    }
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn inner_call(&mut self, k: &mut Continuation, tail: Tail) -> Option<Term> {
        // Scalar entries charge even their tail calls. An enclosing
        // recursion may have been entered from that representation.
        if matches!(self.body.site, Some(Site::Recursion(_))) {
            return None;
        }
        // Handler state and request count are ordinary loop parameters.
        // The header versions are also the exit values, even on zero trips.
        let mut carried = SmallVec::<[usize; 2]>::new();
        if let Some(key) = tail.send {
            let h = self.handler(key)?;
            carried.extend(h.value);
            carried.push(h.count);
        }
        let width = tail.args.count as usize + carried.len();
        let scope = self.available.len();
        let header = self.emit(Kind::Bit, Op::Header(width))?;
        let mut child = Continuation {
            slots: vec![k.slots[0]],
            versions: vec![],
            installs: k.installs,
        };
        for &arg in &k.slots[1..] {
            let initial = arg.id()?;
            let param = self.emit(self.kind(initial), Op::Parameter(initial))?;
            child.slots.push(Term::Value(param));
        }
        for &slot in &carried {
            let initial = k.current(self, slot);
            let param = self.emit(Kind::Int, Op::Parameter(initial))?;
            k.bind(self, slot, param)?;
            child.bind(self, slot, param)?;
        }
        self.statements(&mut child, tail.test, tail.test + 1)?;
        let test = child.slots.last()?.id()?;
        if self.kind(test) != Kind::Bit {
            return None;
        }
        let result = self.read(&child, tail.result)?.id()?;
        let branch = self.emit(Kind::Bit, Op::Repeat(test, tail.again, 0))?;
        self.statements(&mut child, tail.begin, tail.call)?;
        // Read all actuals from the old window. Hoist literal and global
        // inputs before the contiguous parallel assignment.
        let mut next = SmallVec::<[Id; 8]>::new();
        for &src in tail.args.slice(self.p) {
            next.push(self.read(&child, src)?.id()?);
        }
        for &slot in &carried {
            next.push(child.current(self, slot));
        }
        for (j, &arg) in next.iter().enumerate() {
            let kind = self.kind(arg);
            if kind != self.kind(header + 1 + j) {
                return None;
            }
            self.emit(kind, Op::Argument(arg))?;
        }
        let back = self.emit(Kind::Bit, Op::Back(header))?;
        self.body.plan.nodes[branch].op = Op::Repeat(test, tail.again, back);
        self.available.truncate(scope);
        Some(Term::Value(result))
    }
}
