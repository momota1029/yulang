//! Tags of WindowByteDemand. These matches only project a discriminant.
//! All control decisions, including bad calls and bad feeds, use control.rs.
use super::{control::*, data::*};

impl Work<'_> {
    pub(super) fn tag(&self) -> WorkTag {
        match self {
            Self::Value(_) => WorkTag::Value,
            Self::Ask(..) => WorkTag::Ask,
            Self::Eval(..) => WorkTag::Eval,
            Self::Code(..) => WorkTag::Code,
            Self::Fix(..) => WorkTag::Fix,
            Self::Frame(_) => WorkTag::Frame,
            Self::Seal(_) => WorkTag::Seal,
            Self::Stuck => WorkTag::Stuck,
            Self::Abort(_) => WorkTag::Abort,
        }
    }
}
impl Data<'_> {
    pub(super) fn tag(&self) -> ItemTag {
        match self {
            Self::Leaf(_) => ItemTag::Leaf,
            Self::Pair(_) => ItemTag::Pair,
            Self::EmptyRecord => ItemTag::EmptyRecord,
            Self::Record(..) => ItemTag::Record,
            Self::Variant(..) => ItemTag::Variant,
            Self::Closure(..) => ItemTag::Closure,
            Self::Resume(_) => ItemTag::Resume,
            Self::External(_) => ItemTag::External,
            Self::Abort => ItemTag::Abort,
        }
    }
}

impl Plain<'_> {
    pub(super) fn tag(&self) -> PlainTag {
        match self {
            Self::Group(..) => PlainTag::Group,
            Self::Apply(..) => PlainTag::Apply,
            Self::LetE(..) => PlainTag::LetE,
            Self::Branch(..) => PlainTag::Branch,
            Self::Left(..) => PlainTag::Left,
            Self::Right(_) => PlainTag::Right,
            Self::Fst => PlainTag::Fst,
            Self::Snd => PlainTag::Snd,
            Self::First(..) => PlainTag::First,
            Self::Rest(..) => PlainTag::Rest,
            Self::Field(_) => PlainTag::Field,
            Self::Variant(_) => PlainTag::Variant,
            Self::Emit(_) => PlainTag::Emit,
            Self::Resume(_) => PlainTag::Resume,
            Self::Abort => PlainTag::Abort,
        }
    }
}

impl Frame<'_> {
    // A segment starting with an ordinary frame has an implicit seam.
    pub(super) fn wall(&self) -> WallTag {
        match self {
            Self::Plain(_) => WallTag::Seam,
            Self::Wall(Wall::Boundary(_)) => WallTag::Boundary,
            Self::Wall(Wall::Handle(..)) => WallTag::Handle,
        }
    }
}

impl Pulse<'_> {
    pub(super) fn tag(&self) -> PulseTag {
        match self {
            Self::Step(_) => PulseTag::Step,
            Self::Done(_) => PulseTag::Done,
            Self::Request(_) => PulseTag::Request,
            Self::Abort(_) => PulseTag::Abort,
            Self::Error => PulseTag::Error,
        }
    }
}

impl Feed<'_> {
    pub(super) fn tag(&self) -> FeedTag {
        match self {
            Self::Answer(_) => FeedTag::Answer,
            Self::CallResult(_) => FeedTag::CallResult,
            Self::CallPayload(_) => FeedTag::CallPayload,
            Self::CallResume(_) => FeedTag::CallResume,
        }
    }
}
