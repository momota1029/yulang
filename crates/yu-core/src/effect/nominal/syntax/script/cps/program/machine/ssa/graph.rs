//! Every source PC is an entry, including the middle of a composed edge.
//! Locals are parameters of the current entry. A definition passes the
//! surviving prefix and one new argument, never a reference into a frame.
//! Operations with other window shapes transfer control themselves.
use super::*;

#[derive(Default)]
pub(in super::super::super) struct Graph(pub(super) Box<[Block]>);

#[derive(Clone, Copy)]
pub(super) enum Block {
    Bind(u32, Def, Next),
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
    Request(u32, Request),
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

// The destination is a property of the continuation, independent of
// the definition's type. A definition may itself enter a comparison,
// deliver multiple results, or fail before giving a value to Next.
#[derive(Clone, Copy)]
pub(super) enum Def {
    Copy(Src),
    Binary(Arithmetic, Src, Src),
    Not(Src),
    Closure(u32, Args),
    SelectWidths(Src, Args),
    Sibling(Src, u32),
    Primitive(Builtin, Args, u32),
    Label,
    Format(Src, Option<u32>),
    Cast(Src, u32),
    Width(u32),
    Widen(Src, Src, bool),
    Build(u32),
    Project(Src, u32),
    Index(Src, Src),
    Range(Src, Src, bool),
    OpenRange(Src, bool),
    Load(Src),
    Patch(Src, Src, u32),
}

#[derive(Clone, Copy)]
pub(super) enum Request {
    Send(usize, Src),
    Addressed(usize, Src, Src),
    Throw(Src),
}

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
    Branch(u32),
    Jump(u32),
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
                u32::try_from(miss).map_or(Self::Bind, Self::Branch)
            }
            Some(&Instr::Jump(to)) => u32::try_from(to).map_or(Self::Bind, Self::Jump),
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
                .map(|(pc, &op)| Block::lower(op, self.code.get(pc + 1)))
                .collect(),
        );
        self
    }
}

impl Block {
    fn lower(op: Instr, next: Option<&Instr>) -> Self {
        use Instr::*;
        let bind = |d, def| Self::Bind(d, def, Next::after(d, next));
        match op {
            Copy(d, x) => bind(d, Def::Copy(x)),
            Not(d, x) => bind(d, Def::Not(x)),
            Binary(d, op, x, y) => bind(d, Def::Binary(op, x, y)),
            Closure(d, id, up) => bind(d, Def::Closure(id, up)),
            SelectWidths(d, x, args) => bind(d, Def::SelectWidths(x, args)),
            Sibling(d, x, id) => bind(d, Def::Sibling(x, id)),
            Primitive(d, op, args, depth) => bind(d, Def::Primitive(op, args, depth)),
            Label(d) => bind(d, Def::Label),
            Format(d, x, fmt) => bind(d, Def::Format(x, fmt)),
            Cast(d, x, ty) => bind(d, Def::Cast(x, ty)),
            Width(d, id) => bind(d, Def::Width(id)),
            Widen(d, x, src, cmp) => bind(d, Def::Widen(x, src, cmp)),
            Build(d, id) => bind(d, Def::Build(id)),
            Project(d, x, id) => bind(d, Def::Project(x, id)),
            Index(d, x, i) => bind(d, Def::Index(x, i)),
            Range(d, x, y, inc) => bind(d, Def::Range(x, y, inc)),
            OpenRange(d, x, ex) => bind(d, Def::OpenRange(x, ex)),
            Load(d, x) => bind(d, Def::Load(x)),
            Patch(d, x, y, path) => bind(d, Def::Patch(x, y, path)),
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
            Addressed(d, key, label, x) => Self::Request(d, Request::Addressed(key, label, x)),
            Send(d, key, x) => Self::Request(d, Request::Send(key, x)),
            Throw(d, x) => Self::Request(d, Request::Throw(x)),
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
