// Generated from Yulang.WindowByteTables. Do not edit.

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TermTag {
    Var = 0,
    Lit = 1,
    Lam = 2,
    App = 3,
    LetE = 4,
    Branch = 5,
    Pair = 6,
    Fst = 7,
    Snd = 8,
    EmptyRecord = 9,
    Record = 10,
    Field = 11,
    Variant = 12,
    Request = 13,
    Boundary = 14,
    Handler = 15,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WorkTag {
    Value = 0,
    Ask = 1,
    Eval = 2,
    Code = 3,
    Fix = 4,
    Frame = 5,
    Seal = 6,
    Stuck = 7,
    Abort = 8,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ItemTag {
    Leaf = 0,
    Pair = 1,
    EmptyRecord = 2,
    Record = 3,
    Variant = 4,
    Closure = 5,
    Resume = 6,
    External = 7,
    Abort = 8,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlainTag {
    Group = 0,
    Apply = 1,
    LetE = 2,
    Branch = 3,
    Left = 4,
    Right = 5,
    Fst = 6,
    Snd = 7,
    First = 8,
    Rest = 9,
    Field = 10,
    Variant = 11,
    Emit = 12,
    Resume = 13,
    Abort = 14,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WallTag {
    Seam = 0,
    Boundary = 1,
    Handle = 2,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PulseTag {
    Done = 0,
    Request = 1,
    Step = 2,
    Error = 3,
    Abort = 4,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FeedTag {
    Answer = 0,
    CallResult = 1,
    CallPayload = 2,
    CallResume = 3,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Command {
    Lookup = 0,
    Literal = 1,
    Capture = 2,
    EvalApply = 3,
    EvalLet = 4,
    EvalBranch = 5,
    EvalLeft = 6,
    EvalFst = 7,
    EvalSnd = 8,
    Empty = 9,
    EvalFirst = 10,
    EvalField = 11,
    EvalVariant = 12,
    EvalEmit = 13,
    EvalBoundary = 14,
    EvalHandler = 15,
    Body = 16,
    Group = 17,
    Complete = 18,
    Dispatch = 19,
    FetchTerm = 20,
    FetchGroup = 21,
    Unroll = 22,
    Push = 23,
    Seal = 24,
    Error = 25,
    CheckAbort = 26,
    CallClosure = 27,
    CallResume = 28,
    CallGlobal = 29,
    CallAbort = 30,
    Stuck = 31,
    BindGroup = 32,
    BindLet = 33,
    Choose = 34,
    EvalRight = 35,
    Pair = 36,
    Fst = 37,
    Snd = 38,
    EvalRest = 39,
    Record = 40,
    Field = 41,
    Variant = 42,
    Request = 43,
    Reply = 44,
    Raise = 45,
    SkipSeam = 46,
    ExitBoundary = 47,
    HandleReturn = 48,
    Forward = 49,
    Transform = 50,
    Catch = 51,
    Answer = 52,
    ApplyResult = 53,
    ApplyPayload = 54,
    ApplyResume = 55,
    Reject = 56,
}

const ENTER: [Command; 16] = [
    Command::Lookup,
    Command::Literal,
    Command::Capture,
    Command::EvalApply,
    Command::EvalLet,
    Command::EvalBranch,
    Command::EvalLeft,
    Command::EvalFst,
    Command::EvalSnd,
    Command::Empty,
    Command::EvalFirst,
    Command::EvalField,
    Command::EvalVariant,
    Command::EvalEmit,
    Command::EvalBoundary,
    Command::EvalHandler,
];

pub(crate) const fn enter(a: TermTag) -> Command {
    ENTER[a as usize]
}

const GROUP: [Command; 2] = [Command::Body, Command::Group];

pub(crate) const fn group(a: bool) -> Command {
    GROUP[a as usize]
}

const FOCUS: [Command; 9] = [
    Command::Complete,
    Command::Dispatch,
    Command::FetchTerm,
    Command::FetchGroup,
    Command::Unroll,
    Command::Push,
    Command::Seal,
    Command::Error,
    Command::CheckAbort,
];

pub(crate) const fn focus(a: WorkTag) -> Command {
    FOCUS[a as usize]
}

const CALL: [Command; 9] = [
    Command::Stuck,
    Command::Stuck,
    Command::Stuck,
    Command::Stuck,
    Command::Stuck,
    Command::CallClosure,
    Command::CallResume,
    Command::CallGlobal,
    Command::CallAbort,
];

pub(crate) const fn call(a: ItemTag) -> Command {
    CALL[a as usize]
}

const ACCEPT: [[Command; 9]; 15] = [
    [
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
        Command::BindGroup,
    ],
    [
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::CallClosure,
        Command::CallResume,
        Command::CallGlobal,
        Command::CallAbort,
    ],
    [
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
        Command::BindLet,
    ],
    [
        Command::Choose,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
    ],
    [
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
        Command::EvalRight,
    ],
    [
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
        Command::Pair,
    ],
    [
        Command::Stuck,
        Command::Fst,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
    ],
    [
        Command::Stuck,
        Command::Snd,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
    ],
    [
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
        Command::EvalRest,
    ],
    [
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
        Command::Record,
    ],
    [
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
        Command::Field,
    ],
    [
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
        Command::Variant,
    ],
    [
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
        Command::Request,
    ],
    [
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
        Command::Reply,
    ],
    [
        Command::Raise,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
        Command::Stuck,
    ],
];

pub(crate) const fn accept(a: PlainTag, b: ItemTag) -> Command {
    ACCEPT[a as usize][b as usize]
}

const COMPLETE: [Command; 3] = [
    Command::SkipSeam,
    Command::ExitBoundary,
    Command::HandleReturn,
];

pub(crate) const fn complete(a: WallTag) -> Command {
    COMPLETE[a as usize]
}

const DISPATCH: [[Command; 2]; 3] = [
    [Command::Forward, Command::Forward],
    [Command::Transform, Command::Transform],
    [Command::Forward, Command::Catch],
];

pub(crate) const fn dispatch(a: WallTag, b: bool) -> Command {
    DISPATCH[a as usize][b as usize]
}

const FEED: [[Command; 4]; 5] = [
    [
        Command::Reject,
        Command::ApplyResult,
        Command::Reject,
        Command::Reject,
    ],
    [
        Command::Answer,
        Command::Reject,
        Command::ApplyPayload,
        Command::ApplyResume,
    ],
    [
        Command::Reject,
        Command::Reject,
        Command::Reject,
        Command::Reject,
    ],
    [
        Command::Reject,
        Command::Reject,
        Command::Reject,
        Command::Reject,
    ],
    [
        Command::Reject,
        Command::Reject,
        Command::Reject,
        Command::Reject,
    ],
];

pub(crate) const fn feed(a: PulseTag, b: FeedTag) -> Command {
    FEED[a as usize][b as usize]
}
