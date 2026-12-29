//! Numeric arguments in a range body. The iteration variable and the
//! accumulator come from the outer loop. Captures stay in the input bank.
use super::*;

impl Kernel {
    pub(in super::super) fn actuals(
        p: &Program,
        item: u32,
        ops: &[Instr],
        args: Args,
        mut capture: impl FnMut(Src, bool) -> Option<(Slot, Option<Kind>)>,
    ) -> Option<Self> {
        let mut b = Builder {
            skip: 0,
            names: [None; real::SLOTS],
            nodes: Vec::new(),
            counts: (0, 0),
        };
        b.names[0] = Some(b.push(Kind::Int, Expr::Item)?);
        let read =
            |b: &mut Builder,
             x: Src,
             capture: &mut dyn FnMut(Src, bool) -> Option<(Slot, Option<Kind>)>| match x
            {
                Src::Small(n) => b.push(Kind::Int, Expr::Fixed(n.into())),
                Src::Local(i) | Src::Take(i) if i >= item => *b.names.get((i - item) as usize)?,
                Src::Local(i) if i + 1 < item => {
                    let (id, k) = capture(x, false)?;
                    b.push(k?, Expr::Capture(id))
                }
                Src::Const(_) | Src::Up(_) | Src::Global(_) => {
                    let (id, k) = capture(x, false)?;
                    b.push(k?, Expr::Capture(id))
                }
                _ => None,
            };
        // Slot one belongs to the accumulator. It cannot appear as
        // an independent argument to the inner call.
        for &op in ops {
            let (dst, id) = match op {
                Instr::Copy(dst, x) => (dst, read(&mut b, x, &mut capture)?),
                Instr::Binary(dst, op, x, y) => {
                    let (a, b0) = (
                        read(&mut b, x, &mut capture)?,
                        read(&mut b, y, &mut capture)?,
                    );
                    (dst, b.binary(op, a, b0)?)
                }
                Instr::Widen(dst, x, witness, _) => {
                    let id = read(&mut b, x, &mut capture)?;
                    if b.kind(id) != Kind::Real
                        || !(matches!(witness, Src::Minimum(_))
                            || matches!(witness,Src::Local(i) if i+1<item))
                    {
                        return None;
                    }
                    capture(witness, true)?;
                    (dst, id)
                }
                _ => return None,
            };
            let n = dst.checked_sub(item)? as usize;
            if n < 2 || n >= real::SLOTS || n > 2 && b.names[n - 1].is_none() {
                return None;
            }
            b.names[n..].fill(None);
            b.names[n] = Some(id);
        }
        let mut outputs = SmallVec::new();
        for &x in args.slice(p) {
            let id = read(&mut b, x, &mut capture)?;
            let node = &mut b.nodes[id as usize];
            if node.kind == Kind::Bit {
                return None;
            }
            node.exposed = node.kind == Kind::Real;
            outputs.push(id);
        }
        Some(Self {
            nodes: b.nodes,
            outputs,
            fold: false,
            counts: b.counts,
        })
    }
}
