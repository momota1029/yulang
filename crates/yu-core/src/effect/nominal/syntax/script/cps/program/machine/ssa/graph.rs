//! Every source PC is an entry, including the middle of a composed edge.
//! Locals are parameters of the current entry. A definition passes the
//! surviving prefix and one new argument, never a reference into a frame.
//! Operations with other window shapes transfer control themselves.
use super::*;

#[derive(Default)]
pub(in super::super::super) struct Graph(pub(super) Box<[Block]>);

#[derive(Clone, Copy)]
pub(super) enum Block {
    // Single results carry their destination and continuation together.
    Copy(Target, Src),
    Binary(Target, Arithmetic, Src, Src),
    Not(Target, Src),
    Closure(Target, u32, Args),
    SelectWidths(Target, Src, Args),
    Sibling(Target, Src, u32),
    Primitive(Target, Builtin, Args, u32),
    Label(Target),
    Format(Target, Src, Option<u32>),
    Cast(Target, Src, u32),
    Width(Target, u32),
    Widen(Target, Src, Src, bool),
    Build(Target, u32),
    Project(Target, Src, u32),
    Index(Target, Src, Src),
    Range(Target, Src, Src, bool),
    OpenRange(Target, Src, bool),
    Load(Target, Src),
    Patch(Target, Src, Src, u32),
    Exit(Exit, Src),
    Jump(usize),
    Branch(Src, usize),
    Case(Src, u32, usize),
    ListCase(u32, Src, ListTest, usize),
    Gather(u32, Args),
    Recognize(u32, Src, u32),
    Argument(u32, Src, Src, bool),
    Apply(u32, Src, Args, CallMode),
    Install(usize, u32),
    Request(u32, usize, Option<Src>, Src),
    Throw(u32, Src),
    Forward(u32, usize, usize),
    Write(Src, bool),
    Publish(u32, Src),
    Tag(u32, u32, Option<Src>),
    Unpack(u32, Src, u32),
    Batch(u32),
    Bounds,
    Reduce(Src, u32),
    Map(Src, u32),
    Step(u32, Src, Src, usize),
    StepFields(u32, Args, u32, usize),
    Replace(u32, Src),
    Push(u32, Src),
    Open(u32, Src),
    Store(Src, Src, u32),
    Close(usize),
    Invalid,
    Halt,
}

// Keep the operation and its result edge in one dispatch. A definition
// that calls a comparison or supplies multiple results may transfer the
// window itself instead of passing a single value to this continuation.
#[derive(Clone, Copy)]
pub(super) struct Target(pub u32, pub Next);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Exit {
    Caller,
    Delimiter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Next {
    Bind,
    Exit(Exit),
    // A wider target still has a full-sized branch or jump at the next entry.
    Branch(u16),
    Jump(u16),
}

impl Next {
    // Only compose the edge from this particular producer. A suspended
    // call, a different predecessor or the debugger can still enter the
    // successor independently, with its original arguments.
    fn after(dst: u32, op: Option<&Instr>) -> Self {
        match op {
            Some(&Instr::Return(Src::Local(i))) if i == dst => Self::Exit(Exit::Caller),
            Some(&Instr::Leave(Src::Local(i))) if i == dst => Self::Exit(Exit::Delimiter),
            Some(&Instr::Unless(Src::Local(i), miss)) if i == dst => {
                u16::try_from(miss).map_or(Self::Bind, Self::Branch)
            }
            Some(&Instr::Jump(to)) => u16::try_from(to).map_or(Self::Bind, Self::Jump),
            _ => Self::Bind,
        }
    }
}

impl Program {
    // The source instruction stream remains available to the region
    // optimizers and debug symbols. No derived data enters disk images.
    pub(in super::super::super) fn link(mut self) -> Self {
        self.graph = Graph(
            self.code
                .iter()
                .enumerate()
                .map(|(pc, &op)| {
                    if let Instr::Enter(table, width) = op {
                        let Some(handler) = self.handlers.get_mut(table) else {
                            return Block::Invalid;
                        };
                        for arm in &mut handler.arms {
                            if arm.keep && arm.transfer.is_none() {
                                arm.shallow = linear::Shallow::select(
                                    &self.code,
                                    &self.operands,
                                    arm.pc,
                                    width,
                                )
                                .map(Box::new);
                            }
                        }
                    }
                    Block::lower(op, self.code.get(pc + 1))
                })
                .collect(),
        );
        self
    }
}

impl Block {
    fn lower(op: Instr, next: Option<&Instr>) -> Self {
        use Instr::*;
        let target = |d| Target(d, Next::after(d, next));
        match op {
            Copy(d, x) => Self::Copy(target(d), x),
            Not(d, x) => Self::Not(target(d), x),
            Binary(d, op, x, y) => Self::Binary(target(d), op, x, y),
            Closure(d, id, up) => Self::Closure(target(d), id, up),
            SelectWidths(d, x, args) => Self::SelectWidths(target(d), x, args),
            Sibling(d, x, id) => Self::Sibling(target(d), x, id),
            Primitive(d, op, args, depth) => Self::Primitive(target(d), op, args, depth),
            Label(d) => Self::Label(target(d)),
            Format(d, x, fmt) => Self::Format(target(d), x, fmt),
            Cast(d, x, ty) => Self::Cast(target(d), x, ty),
            Width(d, id) => Self::Width(target(d), id),
            Widen(d, x, src, cmp) => Self::Widen(target(d), x, src, cmp),
            Build(d, id) => Self::Build(target(d), id),
            Project(d, x, id) => Self::Project(target(d), x, id),
            Index(d, x, i) => Self::Index(target(d), x, i),
            Range(d, x, y, inc) => Self::Range(target(d), x, y, inc),
            OpenRange(d, x, ex) => Self::OpenRange(target(d), x, ex),
            Load(d, x) => Self::Load(target(d), x),
            Patch(d, x, y, path) => Self::Patch(target(d), x, y, path),
            Return(x) => Self::Exit(Exit::Caller, x),
            Leave(x) => Self::Exit(Exit::Delimiter, x),
            Jump(to) => Self::Jump(to),
            Unless(x, to) => Self::Branch(x, to),
            Case(x, i, to) => Self::Case(x, i, to),
            ListCase(d, x, test, to) => Self::ListCase(d, x, test, to),
            Gather(d, args) => Self::Gather(d, args),
            Recognize(d, x, id) => Self::Recognize(d, x, id),
            Argument(d, f, x, ready) => Self::Argument(d, f, x, ready),
            Call {
                dest,
                function,
                args,
                tail,
                edge,
            } => Self::Apply(dest, function, args, CallMode { tail, edge }),
            Enter(table, width) => Self::Install(table, width),
            Addressed(d, key, label, x) => Self::Request(d, key, Some(label), x),
            Send(d, key, x) => Self::Request(d, key, None, x),
            Throw(d, x) => Self::Throw(d, x),
            Forward(width, table, key) => Self::Forward(width, table, key),
            Write(x, nl) => Self::Write(x, nl),
            Publish(i, x) => Self::Publish(i, x),
            Tag(d, key, x) => Self::Tag(d, key, x),
            Unpack(d, x, n) => Self::Unpack(d, x, n),
            Batch(id) => Self::Batch(id),
            Bounds => Self::Bounds,
            Reduce(f, a) => Self::Reduce(f, a),
            Map(f, a) => Self::Map(f, a),
            Step(d, seq, i, end) => Self::Step(d, seq, i, end),
            StepFields(pos, fields, width, end) => Self::StepFields(pos, fields, width, end),
            Replace(d, x) => Self::Replace(d, x),
            Push(d, x) => Self::Push(d, x),
            Open(d, x) => Self::Open(d, x),
            Store(r, x, path) => Self::Store(r, x, path),
            Close(n) => Self::Close(n),
            Missing => Self::Invalid,
            End => Self::Halt,
        }
    }
}

#[cfg(test)]
mod tests;
