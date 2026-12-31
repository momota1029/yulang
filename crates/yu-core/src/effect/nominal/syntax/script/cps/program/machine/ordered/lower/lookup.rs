//! Keep the fold arguments in the first slots of the arithmetic bank.
//! The two continuations of get read the same prefix. Only the selected
//! continuation runs, and its results are assigned simultaneously.
use super::*;
use arrayvec::ArrayVec;

const MAX_FIELDS: usize = 4;
type Outputs = ArrayVec<Input, MAX_FIELDS>;

pub(in super::super) struct Lookup {
    pub receiver: Src,
    pub map: Ordered,
    slots: Bank,
    prefix: Code,
    key: Input,
    hit: Next,
    miss: Next,
}

struct Next {
    code: Code,
    outputs: Outputs,
}

impl Lookup {
    pub fn lower(p: &Program, pc: usize, up: &[V], seed: &V) -> Option<Self> {
        let mut state = State::new(p, pc, up);
        let mut slots = Bank::default();
        match seed {
            V::Small(x) => {
                slots[0] = *x;
                state.regs[1] = Some(Input::Result(0));
                state.next = 1;
            }
            V::Tuple(fields, false) if (2..=MAX_FIELDS).contains(&fields.len()) => {
                let Instr::Unpack(3, Src::Local(1) | Src::Take(1), n) = *p.code.get(pc)? else {
                    return None;
                };
                if n as usize != fields.len() {
                    return None;
                }
                for (i, field) in fields.iter().enumerate() {
                    let V::Small(x) = field else { return None };
                    slots[i] = *x;
                    state.write(3 + i as u32, Some(Input::Result(i)))?;
                }
                state.pc += 1;
                state.next = fields.len();
            }
            _ => return None,
        }
        let width = state.next;
        let (
            prefix,
            Instr::Call {
                dest,
                function: Src::Function(id),
                args,
                tail: false,
                edge: Edge::Ordinary,
            },
        ) = state.prefix(None)?
        else {
            return None;
        };
        let f = p.functions.get(id as usize)?;
        // ordered_entry already excluded delayed, erased and list arguments.
        let Entry::Ordered(map) = f.entry else {
            return None;
        };
        let MapOp::Get { nil, just } = map.op else {
            return None;
        };
        let &[receiver, x] = args.slice(p) else {
            return None;
        };
        if f.arity != 2 || f.records != 0 || f.lexical != 0 {
            return None;
        }
        let key = state.read(x)?;
        state.write(dest, None)?;
        let arm = |label, present| {
            let mut scope = state.clone();
            let (code, end) = scope.prefix(Some((dest, label, present)))?;
            let mut outputs = Outputs::new();
            match end {
                Instr::Return(src) if width == 1 => outputs.push(scope.read(src)?),
                Instr::Build(dst, product) if width > 1 => {
                    let Product::Tuple(args) = p.products.get(product as usize)? else {
                        return None;
                    };
                    if args.count as usize != width
                        || !matches!(p.code.get(scope.pc),
                            Some(Instr::Return(Src::Local(i) | Src::Take(i))) if *i == dst)
                    {
                        return None;
                    }
                    for &src in args.slice(p) {
                        outputs.push(scope.read(src)?);
                    }
                }
                _ => return None,
            }
            Some(Next { code, outputs })
        };
        Some(Self {
            receiver,
            map,
            slots,
            prefix,
            key,
            hit: arm(just, true)?,
            miss: arm(nil, false)?,
        })
    }

    pub fn run<'a>(
        mut self,
        items: impl Iterator<Item = Option<V>>,
        mut lookup: impl FnMut(Query<'_>) -> Option<Option<&'a V>>,
    ) -> Option<V> {
        let width = self.hit.outputs.len();
        for item in items {
            let item = item?;
            if item.mobile() {
                return None;
            }
            evaluate(&self.prefix, width, &mut self.slots, &item, None)?;
            let query = match self.key {
                Input::Item => Query::new(&item)?,
                x => Query::Integer(x.integer(&self.slots, &item, None)?),
            };
            let old = lookup(query)?;
            let next = if old.is_some() { &self.hit } else { &self.miss };
            evaluate(
                &next.code,
                width + self.prefix.len(),
                &mut self.slots,
                &item,
                old,
            )?;
            let mut values = [0; MAX_FIELDS];
            for (i, x) in next.outputs.iter().enumerate() {
                values[i] = x.integer(&self.slots, &item, old)?;
            }
            self.slots[..width].copy_from_slice(&values[..width]);
        }
        Some(if width == 1 {
            V::Small(self.slots[0])
        } else {
            V::components(self.slots[..width].iter().copied().map(V::Small).collect())
        })
    }
}
