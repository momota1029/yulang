//! Predecode private scalar operations and selections on the checked VM path.
//! A batch changes only its first PC. Jumps and resumptions into the
//! middle still execute the original suffix. See ScriptBatches.select_exact.
use super::{I, Program, Slot, Step, Value, choices::Choices, lists};
use crate::{
    fatal::Exit,
    recursive::branch::{Base, Image, Op},
};
use num_traits::ToPrimitive;

/// A single assignment fits in the existing control word. An index that
/// cannot be represented here simply keeps its original instruction.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Assignment {
    to: u32,
    test: Option<u32>,
    sources: [Source; 2],
}

// Small immediates fit next to their register without widening the tape.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Binary {
    pub(super) to: u32,
    inputs: Inputs,
    op: Op,
}

const INLINE_BYTES: usize = 14;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Inputs {
    Pair([Source; 2]),
    Integer {
        cell: u32,
        literal: i32,
        literal_first: bool,
    },
    TextEq {
        left: u32,
        len: u8,
        bytes: [u8; INLINE_BYTES],
    },
}

#[derive(PartialEq, Eq)]
enum Decoded {
    Lane(Assignment, bool),
    Binary(Binary),
}

mod rows;

#[derive(Clone)]
pub(crate) enum Selection {
    Pairs(Pairs),
    Rows(rows::Rows),
}

#[derive(Clone)]
pub(crate) struct Pairs {
    test: Option<u32>,
    first: usize,
    lists: bool,
    fields: Box<[[Source; 2]]>,
}

impl Program {
    /// Called only after step validation. A relocated script and a
    /// public scalar keep their ordinary dispatch and publication.
    pub(crate) fn group_selections(&self, steps: &mut [Step], private: impl Fn(usize) -> bool) {
        if self.relocation.is_some() {
            return;
        }
        let image = &self.executable.0;
        let mut fields = Vec::new();
        let mut open: Option<(Assignment, bool)> = None;
        // The last iteration flushes a run ending at the end of the tape.
        // Decode the first unrelated step only once, even for singletons.
        let mut pc = 0;
        while pc <= steps.len() {
            let next = match steps.get(pc).and_then(|step| decode(image, step, &private)) {
                Some(Decoded::Lane(lane, lists)) => Some((lane, lists)),
                Some(Decoded::Binary(op)) => {
                    steps[pc] = Step::Binary(op);
                    None
                }
                None => None,
            };
            if let Some((head, lists)) = open {
                if let Some((a, list)) = next
                    && head.test == a.test
                    && lists == list
                    && a.to.checked_sub(head.to).map(|n| n as usize) == Some(fields.len())
                {
                    fields.push(a.sources);
                    pc += 1;
                    continue;
                }
                head.install(&mut steps[pc - fields.len()..pc], &fields, lists);
                fields.clear();
            }
            if next.is_none()
                && pc < steps.len()
                && let Some(rows) = rows::Rows::read(image, &steps[pc..], &private)
            {
                let n = rows.width();
                steps[pc] = Step::Select(Box::new(Selection::Rows(rows)));
                open = None;
                pc += n;
                continue;
            }
            pc += 1;
            open = next;
            if let Some((head, _)) = next {
                fields.push(head.sources);
            }
        }
    }
}

impl Assignment {
    fn install(self, steps: &mut [Step], fields: &[[Source; 2]], lists: bool) {
        if fields.len() >= 4 {
            steps[0] = Step::Select(Box::new(Selection::Pairs(Pairs {
                test: self.test,
                first: self.to as usize,
                lists,
                fields: fields.into(),
            })));
        } else if !lists {
            // Small groups need no allocation. Retain every entry point.
            for (i, step) in steps.iter_mut().enumerate() {
                *step = Step::Assign(Assignment {
                    to: self.to + i as u32,
                    test: self.test,
                    sources: fields[i],
                });
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Cell(u32),
    // A position in this image's storage. Rebinding a literal must
    // be visible without rebuilding the control tape.
    Literal(u32),
    // Branch arms are part of the checked control flow. Only standalone
    // text inputs can be rebound after preparation (Program::rebind_text).
    Bit(bool),
}

fn decode(image: &Image, step: &Step, private: &impl Fn(usize) -> bool) -> Option<Decoded> {
    match *step {
        Step::Eval(to) if private(to) => {
            let index = image.public().checked_add(to)?;
            let body = image.bodies.get(index)?;
            body.entries[Base::Bool as usize].as_ref()?;
            let to = u32::try_from(to).ok()?;
            let source = |op: &I, offset| match op {
                I::Capture(i) if *i < to as usize => Some(Source::Cell(*i as u32)),
                I::Push(Value::Bit(b)) if matches!(offset, 2 | 4) => Some(Source::Bit(*b)),
                I::Push(_) => Some(Source::Literal(image.bodies.position(index, offset)?)),
                _ => None,
            };
            use super::super::short::Short;
            let (test, sources) = match Short::read(body.code, source)? {
                Short::Atom(x) => (None, [x; 2]),
                // Append uses the scratch buffer in Machine::direct.
                Short::Binary(a, op, b) if op != Op::Append => {
                    let inputs = Inputs::prepare(image, body.code, op, [a, b]);
                    return Some(Decoded::Binary(Binary { to, inputs, op }));
                }
                Short::Select(Source::Cell(test), yes, no) => (Some(test), [no, yes]),
                _ => return None,
            };
            Some(Decoded::Lane(Assignment { to, test, sources }, false))
        }
        Step::List(ref inst) if inst.cast.is_none() => {
            let lists::Op::Select { test, yes, no } = inst.op else {
                return None;
            };
            let to = u32::try_from(inst.to).ok()?;
            let sources = [Source::Cell(no as u32), Source::Cell(yes as u32)];
            (test < inst.to && yes < inst.to && no < inst.to).then_some(Decoded::Lane(
                Assignment {
                    to,
                    test: Some(test as u32),
                    sources,
                },
                true,
            ))
        }
        _ => None,
    }
}

fn arm(test: Option<u32>, cells: &[Slot]) -> Option<usize> {
    let Some(i) = test else { return Some(1) };
    let Value::Bit(b) = cells.get(i as usize)?.atom()?.value else {
        return None;
    };
    Some(b as usize)
}

impl Source {
    #[inline]
    fn scalar<'a>(self, image: &'a Image, inputs: &'a [Slot]) -> Option<&'a Value> {
        match self {
            Self::Cell(i) => {
                let cell = inputs.get(i as usize)?.atom()?;
                cell.tag.is_none().then_some(&cell.value)
            }
            Self::Bit(false) => Some(&Value::Bit(false)),
            Self::Bit(true) => Some(&Value::Bit(true)),
            Self::Literal(i) => literal(image, inputs.len(), i),
        }
    }
}

#[inline(never)]
fn literal(image: &Image, to: usize, position: u32) -> Option<&Value> {
    match image.bodies.instruction(image.public() + to, position)? {
        I::Push(v) => Some(v),
        _ => None,
    }
}

impl Inputs {
    fn prepare(image: &Image, code: &[I], op: Op, pair: [Source; 2]) -> Self {
        let (cell, at) = match pair {
            [Source::Cell(i), Source::Literal(_)] => (i, 1),
            [Source::Literal(_), Source::Cell(i)] => (i, 0),
            _ => return Self::Pair(pair),
        };
        if !image.bodies.binary_literals_intact() {
            return Self::Pair(pair);
        }
        // Short::Binary established the two operand positions.
        match (&code[at], op) {
            (I::Push(Value::Text(s)), Op::TextEq) if at == 1 && s.len() <= INLINE_BYTES => {
                let mut bytes = [0; INLINE_BYTES];
                bytes[..s.len()].copy_from_slice(s.as_bytes());
                Self::TextEq {
                    left: cell,
                    len: s.len() as u8,
                    bytes,
                }
            }
            (
                I::Push(Value::Num(n)),
                Op::Add | Op::Sub | Op::Mul | Op::Eq | Op::Less | Op::Greater,
            ) if let Some(literal) = n.to_i32() => Self::Integer {
                cell,
                literal,
                literal_first: at == 0,
            },
            _ => Self::Pair(pair),
        }
    }
}

impl Binary {
    #[inline(always)]
    pub(super) fn evaluate(&self, image: &Image, cells: &[Slot]) -> Option<Exit<Value>> {
        let inputs = cells.get(..self.to as usize)?;
        match &self.inputs {
            Inputs::Pair([a, b]) => {
                let left = a.scalar(image, inputs)?;
                let right = b.scalar(image, inputs)?;
                self.op.borrowed(left, right)
            }
            Inputs::Integer {
                cell,
                literal,
                literal_first,
            } => {
                if !image.bodies.binary_literals_intact() {
                    return None;
                }
                let x = Source::Cell(*cell).scalar(image, inputs)?;
                let Value::Num(n) = x else { return None };
                if let Some(a) = n.to_i64() {
                    let b = i64::from(*literal);
                    let (l, r) = if *literal_first { (b, a) } else { (a, b) };
                    if let Some(result) = super::word::binary(self.op, l, r) {
                        return Some(Exit::Return(result));
                    }
                }
                // Keep the exact operation on this path so the same observer
                // and snapshot logic receives the unbounded result.
                let y = Value::Num((*literal).into());
                let (l, r) = if *literal_first { (&y, x) } else { (x, &y) };
                self.op.borrowed(l, r)
            }
            Inputs::TextEq { left, len, bytes } => {
                if !image.bodies.binary_literals_intact() {
                    return None;
                }
                let Value::Text(s) = Source::Cell(*left).scalar(image, inputs)? else {
                    return None;
                };
                let equal = s.as_bytes() == &bytes[..*len as usize];
                Some(Exit::Return(Value::Bit(equal)))
            }
        }
    }

    #[cfg(test)]
    fn replay(mut self, image: &Image) -> Option<Self> {
        // A disabled immediate executes the original initializer.
        if !image.bodies.binary_literals_intact() {
            let (cell, at) = match self.inputs {
                Inputs::Integer {
                    cell,
                    literal_first,
                    ..
                } => (cell, usize::from(!literal_first)),
                Inputs::TextEq { left, .. } => (left, 1),
                Inputs::Pair(_) => return Some(self),
            };
            let position = image
                .bodies
                .position(image.public() + self.to as usize, at as u32)?;
            let mut pair = [Source::Cell(cell); 2];
            pair[at] = Source::Literal(position);
            self.inputs = Inputs::Pair(pair);
        }
        Some(self)
    }
}

/// Only the immediately following guard may use the saved bit. The
/// register itself remains live for merges, snapshots and later reads.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Stored {
    Bit(usize, bool),
    Other,
}

impl Stored {
    #[inline]
    pub(super) fn next_jump(self, steps: &[Step], pc: &mut usize) -> Option<usize> {
        if let Self::Bit(to, bit) = self
            && let Some(Step::Unless { test, target }) = steps.get(*pc)
            && *test == to
        {
            *pc += 1;
            return (!bit).then_some(*target);
        }
        None
    }
}

impl Assignment {
    #[inline]
    pub(super) fn execute(
        &self,
        image: &Image,
        cells: &mut [Slot],
        choices: &mut Choices,
        publish: &mut impl FnMut(Option<usize>, &Value) -> Option<()>,
    ) -> Option<Stored> {
        let to = self.to as usize;
        // Check the selected source and publish before recording a write.
        // A boolean fits in a local across the snapshot of the old registers.
        let bit = match self.sources[arm(self.test, cells)?] {
            Source::Cell(i) => {
                let i = i as usize;
                let cell = cells.get(..to)?.get(i)?.atom()?;
                if cell.tag.is_some() {
                    return None;
                }
                publish(Some(to), &cell.value)?;
                let Value::Bit(b) = cell.value else {
                    // PrefixTransfer.earlier: saving cannot change the prefix.
                    choices.before_write(cells, to)?;
                    let (prefix, out) = cells.split_at_mut(to);
                    out[0].copy_scalar(&prefix.get(i)?.atom()?.value);
                    return Some(Stored::Other);
                };
                b
            }
            Source::Bit(b) => {
                publish(Some(to), &Value::Bit(b))?;
                b
            }
            Source::Literal(i) => {
                let v = literal(image, to, i)?;
                publish(Some(to), v)?;
                let Value::Bit(b) = *v else {
                    choices.destination(cells, to)?.copy_scalar(v);
                    return Some(Stored::Other);
                };
                b
            }
        };
        choices.destination(cells, to)?.write_bit(bit);
        Some(Stored::Bit(to, bit))
    }
}

impl Selection {
    #[cfg(test)]
    pub(crate) fn replay_row_shape(&self) -> Option<(usize, usize)> {
        let Self::Rows(rows) = self else { return None };
        Some((rows.width(), rows.tests.len()))
    }

    #[cfg(test)]
    pub(crate) fn replay_scalar_width(&self) -> Option<usize> {
        match self {
            Self::Rows(rows) => Some(rows.width()),
            Self::Pairs(run) => (!run.lists).then_some(run.fields.len()),
        }
    }

    #[cfg(test)]
    pub(crate) fn replay_list_fields(&self) -> Option<(usize, usize, Vec<(usize, usize)>)> {
        let Self::Pairs(run) = self else { return None };
        if !run.lists {
            return None;
        }
        let fields = run
            .fields
            .iter()
            .map(|pair| match *pair {
                [Source::Cell(no), Source::Cell(yes)] => Some((no as usize, yes as usize)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some((run.test? as usize, run.first, fields))
    }

    pub(super) fn execute(
        &self,
        image: &Image,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        match self {
            Self::Pairs(run) => run.execute(image, cells, choices),
            Self::Rows(rows) => rows.execute(image, cells, choices),
        }
    }
}

impl Pairs {
    fn execute(&self, image: &Image, cells: &mut [Slot], choices: &mut Choices) -> Option<usize> {
        let b = arm(self.test, cells)?;
        let end = self.first + self.fields.len();
        // No observations inside a group. Save each old destination once,
        // then read from the updated prefix in original instruction order.
        let cells = choices.write_prefix(cells, self.first..end)?;
        for (to, pair) in (self.first..end).zip(&self.fields) {
            let (inputs, outputs) = cells.split_at_mut(to);
            let dst = &mut outputs[0];
            if self.lists {
                let Source::Cell(i) = pair[b] else {
                    return None;
                };
                let Slot::List(xs) = inputs.get(i as usize)? else {
                    return None;
                };
                *dst = Slot::List(xs.clone());
            } else {
                dst.copy_scalar(pair[b].scalar(image, inputs)?);
            }
        }
        Some(self.fields.len())
    }
}

#[cfg(test)]
impl Program {
    /// The collector certificates consume scalar instructions at their
    /// original PCs. Check the actual tape against the image, including
    /// both arms and every untouched interior PC, before projecting it.
    pub(crate) fn replay_assignments(
        &self,
        steps: &[Step],
        private: impl Fn(usize) -> bool,
    ) -> Option<Vec<Step>> {
        let mut original = steps.to_vec();
        for (pc, step) in steps.iter().enumerate() {
            let assignment = match step {
                Step::Binary(op) => {
                    let eval = Step::Eval(op.to as usize);
                    if decode(self.image(), &eval, &private)?
                        != Decoded::Binary(op.replay(self.image())?)
                    {
                        return None;
                    }
                    original[pc] = eval;
                    continue;
                }
                Step::Assign(a) => *a,
                Step::Select(batch) => {
                    let run = match batch.as_ref() {
                        Selection::Rows(rows) => {
                            original[pc] = Step::Eval(rows.first);
                            if rows::Rows::read(self.image(), &original[pc..], &private)?.ne(rows) {
                                return None;
                            }
                            continue;
                        }
                        Selection::Pairs(run) if run.lists => continue,
                        Selection::Pairs(run) => run,
                    };
                    for (j, sources) in run.fields.iter().enumerate().skip(1) {
                        let next = steps.get(pc + j)?;
                        let Decoded::Lane(a, false) = decode(self.image(), next, &private)? else {
                            return None;
                        };
                        if a.test != run.test
                            || a.to as usize != run.first + j
                            || a.sources != *sources
                        {
                            return None;
                        }
                    }
                    Assignment {
                        to: run.first.try_into().ok()?,
                        test: run.test,
                        sources: *run.fields.first()?,
                    }
                }
                _ => continue,
            };
            let eval = Step::Eval(assignment.to as usize);
            if decode(self.image(), &eval, &private)? != Decoded::Lane(assignment, false) {
                return None;
            }
            original[pc] = eval;
        }
        Some(original)
    }
}

#[cfg(test)]
mod tests;
