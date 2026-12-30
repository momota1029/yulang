//! Machine integers are an unboxed representation of exact integers.
//! An overflowing *operation* widens. Nothing re-executes earlier code.
use super::super::visibility::Crossing;
use super::*;
use crate::{fatal::Exit, recursive::branch::Op};
use machine::Packet;
use num_bigint::BigInt;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

mod block;
pub(super) use block::Block;
pub(super) mod dense;
mod packed;
mod products;
mod render;
mod rows;
use crate::effect::nominal::syntax::script::product::Rendering;
mod text;

// Keep the small product and its elements in one allocation.
pub(super) type Components = smallvec::SmallVec<[V; 3]>;

#[derive(Clone)]
pub(super) enum V {
    Unit,
    Small(i64),
    Float(u64),
    Bit(bool),
    Width(Union, Option<Base>),
    Minimum(Base),
    // Operand of Eq only, including a partially applied .eq. Keep
    // the original storage until a corresponding pair is reached.
    CompareReal(Rc<V>),
    // A short capture fits beside the tag, in the same register as a
    // machine integer. No borrowed slice survives the input row.
    ShortText(arrayvec::ArrayString<8>),
    Joined(Rc<text::Joined>),
    Scalar(Rc<Value>),
    Dense(Rc<dense::Array>),
    Tuple(Rc<Components>, bool),
    Struct(Rc<Instance>, bool),
    List(u32, Rc<Sequence>),
    Empty,
    // The one element carries the same source as Elements::Shots.
    ShotList(Rc<Packet>),
    Record(Rc<BTreeMap<Arc<str>, V>>, bool),
    Range(Rc<Interval>),
    Function(u32),
    Constructor(u32),
    Variant(Rc<(Arc<Tag>, Option<V>)>, bool),
    Operation(u32),
    Closure(u32, Rc<Closure>),
    Partial(Rc<Partial>),
    Resume(Rc<Packet>),
    Suspended(u32, Rc<Packet>),
    Ready(Rc<V>),
    Reference(usize),
    Label(usize),
    Crossed(Rc<(Transport, V)>, Boundary),
}

#[derive(Clone)]
pub(super) enum Sequence {
    One(V, Elements),
    Flat(VecDeque<V>, Elements),
    // Absolute exclusive end in the original storage. The start is
    // still carried by V::List. Only non-mobile sequences use a view.
    Prefix { source: Rc<Sequence>, end: usize },
    Packed(packed::Packed),
    Block(Block),
    Rows(Rc<rows::Rows>),
    Range { first: BigInt, len: usize },
}

// Conservative summary, closed under slicing and concatenation.
// Only an unmixed list of raw shots has a single continuation source.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Elements {
    Plain,
    Numbers(Base),
    Shots((usize, usize)),
    Mixed,
}

impl Elements {
    fn of(x: &V) -> Self {
        if let V::Resume(k) = x {
            Self::Shots(k.source)
        } else if x.mobile() {
            Self::Mixed
        } else {
            Self::Plain
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.plain() && other.plain() {
            Self::Plain
        } else {
            Self::Mixed
        }
    }

    fn plain(self) -> bool {
        matches!(self, Self::Plain | Self::Numbers(_))
    }

    pub fn add(&mut self, x: &V, empty: bool) {
        // FixedElements.extend: a matching word is already fixed by
        // V::widen. Preserve only a previously checked conversion.
        if let Self::Numbers(base) = *self {
            let same = match x {
                V::Float(_) => base == Base::Float,
                V::Small(_) => base == Base::Int,
                V::Bit(_) => base == Base::Bool,
                V::Scalar(v) => base == v.kind(),
                _ => false,
            };
            if same {
                return;
            }
        }
        let next = Self::of(x);
        *self = if empty { next } else { self.join(next) };
    }

    pub fn invalidate(&mut self, value: &V) {
        if !self.plain() || value.mobile() {
            *self = Self::Mixed;
        } else {
            *self = Self::Plain;
        }
    }
}

pub(super) struct Interval {
    pub first: BigInt,
    pub exclude: bool,
    pub end: Option<BigInt>,
    pub inclusive: bool,
}

#[derive(Clone)]
pub(super) struct Instance {
    pub layout: Arc<Structure>,
    pub fields: Vec<V>,
}

// Each pair gives the first activation id and the number of protected
// parameters introduced by one lexical call. No handler address escapes.
pub(super) type Owners = Box<[(usize, usize)]>;

#[derive(Clone, Copy)]
pub(super) enum Boundary {
    Parameter,
    Callback,
}

#[derive(Clone, Copy)]
enum Movement<'a> {
    Receive(Transport, Option<&'a TagPermissions>),
    Pass(Transport),
    Leave(usize, usize),
}

impl Movement<'_> {
    // A permission belongs to one path in one parameter. An unlisted
    // branch inherits the original mask but cannot search a sibling's
    // table when it happens to contain the same tag further down.
    fn select(self, matches: impl Fn(&GrantKey) -> bool) -> Option<Self> {
        let Self::Receive(t, Some(table)) = self else {
            return None;
        };
        let grants = table.get(&t.grant)?;
        Some(match grants.iter().find(|(key, _)| matches(key)) {
            Some(&(_, grant)) => Self::Receive(Transport { grant, ..t }, Some(table)),
            None => Self::Receive(t, None),
        })
    }
}

#[derive(Clone)]
pub(super) struct Closure {
    pub owners: Owners,
    pub captures: smallvec::SmallVec<[V; 2]>,
    pub guard: Option<Transport>,
}

#[derive(Clone)]
pub(super) struct Partial {
    pub owners: Owners,
    pub callee: V,
    pub args: Box<[V]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Transport {
    pub edge: Crossing,
    pub grant: usize,
}

impl Transport {
    pub fn inverse(self) -> Self {
        Self {
            edge: self.edge.inverse(),
            ..self
        }
    }
}

impl V {
    pub fn pack(x: Value) -> V {
        match x {
            Value::Num(ref n) if let Ok(i) = i64::try_from(n) => Self::Small(i),
            Value::Bit(b) => Self::Bit(b),
            Value::Float(bits) => Self::Float(bits),
            other => Self::Scalar(Rc::new(other)),
        }
    }

    // All integers through ±2^53 are exactly representable. Larger
    // integers and rationals use the shared correctly rounded conversion.
    #[inline]
    pub(super) fn exact_real(&self) -> Option<f64> {
        match *self {
            Self::Float(bits) => Some(f64::from_bits(bits)),
            Self::Small(n) if n.unsigned_abs() <= 1 << 53 => Some(n as f64),
            _ => None,
        }
    }

    pub fn is_scalar(&self) -> bool {
        matches!(
            self,
            Self::Small(_)
                | Self::Float(_)
                | Self::Bit(_)
                | Self::ShortText(_)
                | Self::Joined(_)
                | Self::Scalar(_)
        )
    }

    pub fn scalar(self) -> Run<Value> {
        Ok(match self {
            Self::Small(i) => Value::Num(i.into()),
            Self::Float(bits) => Value::Float(bits),
            Self::Bit(b) => Value::Bit(b),
            Self::ShortText(s) => Value::Text(s.as_str().into()),
            Self::Joined(t) => Value::Text(t.shared().clone()),
            Self::Scalar(v) => Rc::unwrap_or_clone(v),
            _ => return Err(Invalid),
        })
    }

    pub fn bit(self) -> Run<bool> {
        match self {
            Self::Bit(b) => Ok(b),
            _ => Err(Invalid),
        }
    }

    // A checked block cannot observe crossings (RegisterCalls.checks_crossing).
    // Keep guarded suspensions in the general interpreter.
    pub(super) fn numeric_view(&self) -> Option<&Self> {
        let mut v = self;
        while let Self::Crossed(pair, _) = v {
            v = &pair.1;
        }
        (!matches!(v, Self::Closure(_, f) if f.guard.is_some())).then_some(v)
    }

    pub fn delayed(&self, p: &Program) -> bool {
        let mut f = self;
        let mut seen = 0;
        loop {
            match f {
                Self::Partial(part) => {
                    seen += part.args.len();
                    f = &part.callee;
                }
                Self::Crossed(pair, _) => f = &pair.1,
                _ => {
                    return f.function().is_some_and(|id| {
                        seen < 64 && p.functions[id as usize].delayed & (1 << seen) != 0
                    });
                }
            }
        }
    }

    pub fn widen(self, target: Option<&Shape>) -> Run<Self> {
        match target {
            None => Ok(self),
            Some(Shape::Number(Base::Float)) if let Some(x) = self.exact_real() => {
                Ok(Self::Float(x.to_bits()))
            }
            Some(Shape::Number(t)) => Ok(Self::pack(self.scalar()?.convert(*t).ok_or(Invalid)?)),
            Some(Shape::Record(view)) => {
                let Self::Record(fields, _) = self else {
                    return Err(Invalid);
                };
                let mut from = Rc::unwrap_or_clone(fields);
                let mut out = BTreeMap::new();
                let mut mobile = false;
                for field in view.iter() {
                    if let Some(item) = from.remove(&field.name) {
                        let v = item.widen(field.shape.as_ref())?;
                        mobile |= v.mobile();
                        out.insert(field.name.clone(), v);
                    } else if !field.optional {
                        return Err(Invalid);
                    }
                }
                Ok(Self::Record(Rc::new(out), mobile))
            }
            Some(Shape::Structure(fields)) => {
                let Self::Struct(mut data, has) = self else {
                    return Err(Invalid);
                };
                if data.fields.len() != fields.len() {
                    return Err(Invalid);
                }
                for (v, ty) in Rc::make_mut(&mut data).fields.iter_mut().zip(fields.iter()) {
                    *v = std::mem::replace(v, Self::Unit).widen(ty.as_ref())?;
                }
                Ok(Self::Struct(data, has))
            }
            Some(Shape::Variant(tags)) => {
                let Self::Variant(pair, has) = self else {
                    return Err(Invalid);
                };
                let Some((_, shape)) = tags.iter().find(|(tag, _)| *tag == pair.0.name) else {
                    return Ok(Self::Variant(pair, has));
                };
                let (tag, value) = Rc::unwrap_or_clone(pair);
                Ok(Self::tagged(
                    tag,
                    Some(value.ok_or(Invalid)?.widen(Some(shape))?),
                ))
            }
            Some(Shape::Reference(run)) => {
                if matches!(self, Self::Reference(_)) {
                    return Ok(self);
                }
                let Self::Record(mut fields, _) = self else {
                    return Err(Invalid);
                };
                let callback = Rc::make_mut(&mut fields).get_mut("run").ok_or(Invalid)?;
                *callback = std::mem::replace(callback, Self::Unit).widen(Some(run))?;
                Ok(Self::Record(fields, true))
            }
            Some(Shape::Callback(id)) => {
                if !self.mobile() {
                    return Err(Invalid);
                }
                Ok(Self::Closure(
                    *id,
                    Rc::new(Closure {
                        owners: Box::default(),
                        captures: smallvec::smallvec![self],
                        guard: None,
                    }),
                ))
            }
            Some(Shape::Dense(t)) => {
                let Self::Dense(a) = self else {
                    return Err(Invalid);
                };
                a.widen(*t)
            }
            Some(Shape::Tuple(pattern)) => {
                let Self::Tuple(mut tuple, has) = self else {
                    return Err(Invalid);
                };
                if tuple.len() != pattern.len() {
                    return Err(Invalid);
                }
                for (v, ty) in Rc::make_mut(&mut tuple).iter_mut().zip(pattern.iter()) {
                    *v = std::mem::replace(v, Self::Unit).widen(ty.as_ref())?;
                }
                Ok(Self::Tuple(tuple, has))
            }
            Some(Shape::List(item)) => {
                if let Self::List(_, data) = &self
                    && match data.storage() {
                        Sequence::Packed(xs) => xs.matches(item),
                        Sequence::Range { .. } => {
                            matches!(item.as_ref(), Shape::Number(Base::Int))
                        }
                        Sequence::Flat(_, Elements::Numbers(t)) => {
                            matches!(item.as_ref(),Shape::Number(to) if to==t)
                        }
                        _ => false,
                    }
                {
                    return Ok(self);
                }
                let (mut values, mut kind) = self.into_flat()?;
                for v in &mut values {
                    *v = std::mem::replace(v, Self::Unit).widen(Some(item))?;
                }
                if let Shape::Number(t) = item.as_ref() {
                    kind = Elements::Numbers(*t);
                }
                Ok(Self::list(values, kind))
            }
        }
    }

    pub fn sibling(&self, id: u32) -> Run<Self> {
        match self {
            Self::Closure(_, env) => Ok(Self::Closure(id, env.clone())),
            Self::Function(_) => Ok(Self::Function(id)),
            _ => Err(Invalid),
        }
    }

    pub fn function(&self) -> Option<u32> {
        match self {
            Self::Function(id) => Some(*id),
            Self::Closure(id, _) => Some(*id),
            _ => None,
        }
    }

    pub fn queue_source(&self) -> Option<(usize, usize)> {
        let kind = match self {
            Self::ShotList(k) => Elements::Shots(k.source),
            Self::List(_, seq) => seq.kind(),
            _ => return None,
        };
        if let Elements::Shots(source) = kind {
            Some(source)
        } else {
            None
        }
    }

    pub fn internal_queue(&self, p: &Program, id: u32) -> bool {
        self.queue_source()
            .is_some_and(|(h, _)| p.handlers[h].owner == Some(id as usize))
    }

    pub fn tuple(items: Vec<V>) -> Self {
        Self::components(Components::from_vec(items))
    }

    pub fn components(items: Components) -> Self {
        let has = items.iter().any(Self::mobile);
        Self::Tuple(Rc::new(items), has)
    }

    pub fn record(items: BTreeMap<Arc<str>, V>) -> Self {
        let has = items.values().any(Self::mobile);
        Self::Record(Rc::new(items), has)
    }

    pub fn tagged(label: Arc<Tag>, x: Option<V>) -> Self {
        let has = x.as_ref().is_some_and(Self::mobile);
        Self::Variant(Rc::new((label, x)), has)
    }

    // A cached negative answer avoids traversing numeric collections
    // whenever they pass through a function or a callback.
    pub fn mobile(&self) -> bool {
        match self {
            Self::Ready(inner) => inner.mobile(),
            Self::Function(_)
            | Self::Closure(..)
            | Self::Suspended(..)
            | Self::Resume(_)
            | Self::ShotList(_)
            | Self::Crossed(..)
            | Self::Partial(_)
            | Self::Operation(_) => true,
            Self::Struct(_, has)
            | Self::Tuple(_, has)
            | Self::Record(_, has)
            | Self::Variant(_, has) => *has,
            Self::List(skip, xs) => !xs.kind().plain() && xs.len() > *skip as usize,
            _ => false,
        }
    }

    pub fn protect(self, t: Transport, tags: &TagPermissions) -> Self {
        self.cross(Movement::Receive(t, (!tags.is_empty()).then_some(tags)))
    }

    pub fn transported(self, t: Transport) -> Self {
        self.cross(Movement::Pass(t))
    }

    pub(super) fn released(self, first: usize, end: usize) -> Self {
        self.cross(Movement::Leave(first, end))
    }

    // A parameter returned as a value leaves the receiving scope. A
    // crossing on a callback result still has to balance the crossing
    // on its argument, even if that result is a partial application.
    // Peel chains iteratively. Keep the environments of nested closures
    // opaque: they refer to the scope in which the closure was built.
    fn leave_parameters(mut self, ids: std::ops::Range<usize>) -> Self {
        let mut prefix = smallvec::SmallVec::<[(Transport, Boundary); 2]>::new();
        while let Self::Crossed(pair, source) = self {
            if matches!(source, Boundary::Parameter)
                && let Crossing::Guard(i) = pair.0.edge
                && ids.contains(&i)
            {
                self = Rc::unwrap_or_clone(pair).1;
            } else if matches!(pair.1, Self::Crossed(..)) {
                prefix.push((pair.0, source));
                self = Rc::unwrap_or_clone(pair).1;
            } else {
                self = Self::Crossed(pair, source);
                break;
            }
        }
        for (edge, source) in prefix.into_iter().rev() {
            self = Self::Crossed(Rc::new((edge, self)), source);
        }
        self
    }

    fn cross(self, how: Movement<'_>) -> Self {
        if !self.mobile() {
            return self;
        }
        let step = |v: &mut V| *v = std::mem::replace(v, Self::Unit).cross(how);
        let enter = |v: Self, grant: Option<usize>| {
            if let (Movement::Receive(t, _), Some(grant)) = (how, grant) {
                v.cross(Movement::Receive(Transport { grant, ..t }, None))
            } else {
                v.cross(how)
            }
        };
        let fields = |xs: &mut [Self], grants: &[Option<usize>]| {
            debug_assert_eq!(xs.len(), grants.len());
            for (v, &grant) in xs.iter_mut().zip(grants) {
                *v = enter(std::mem::replace(v, Self::Unit), grant);
            }
        };
        match self {
            Self::Struct(mut data, _) => {
                let item = Rc::make_mut(&mut data);
                fields(&mut item.fields, &item.layout.grants);
                Self::Struct(data, true)
            }
            Self::Tuple(mut xs, _) => {
                for (i, v) in Rc::make_mut(&mut xs).iter_mut().enumerate() {
                    let next = how.select(|k| matches!(k, GrantKey::Index(n) if *n == i));
                    *v = std::mem::replace(v, Self::Unit).cross(next.unwrap_or(how));
                }
                Self::Tuple(xs, true)
            }
            Self::Record(mut xs, _) => {
                for (name, v) in Rc::make_mut(&mut xs).iter_mut() {
                    let next = how.select(|k| matches!(k, GrantKey::Field(n) if n == name));
                    *v = std::mem::replace(v, Self::Unit).cross(next.unwrap_or(how));
                }
                Self::Record(xs, true)
            }
            Self::ShotList(_) if matches!(how, Movement::Leave(..)) => self,
            Self::List(_, ref xs)
                if matches!(how, Movement::Leave(..))
                    && matches!(xs.kind(), Elements::Shots(_)) =>
            {
                self
            }
            Self::ShotList(k) => Self::single(Self::Resume(k).cross(how)),
            Self::List(offset, mut xs) => {
                match Rc::make_mut(&mut xs) {
                    Sequence::Flat(items, kind) => {
                        *kind = Elements::Mixed;
                        items.iter_mut().skip(offset as usize).for_each(step);
                    }
                    Sequence::One(v, kind) => {
                        *kind = Elements::Mixed;
                        step(v);
                    }
                    Sequence::Block(_)
                    | Sequence::Rows(_)
                    | Sequence::Packed(_)
                    | Sequence::Range { .. }
                    | Sequence::Prefix { .. } => {
                        unreachable!("non-mobile sequence")
                    }
                }
                Self::List(offset, xs)
            }
            Self::Variant(pair, _) => {
                let (tag, x) = Rc::unwrap_or_clone(pair);
                if let Some(next) = how.select(|k| matches!(k, GrantKey::Tag(n) if *n == tag.name))
                {
                    return Self::tagged(tag, x.map(|v| v.cross(next)));
                }
                let x = x.map(|v| match tag.grants.as_ref() {
                    [] => v.cross(how),
                    [_] if !tag.named.is_empty() => {
                        let Self::Record(mut xs, mobile) = v else {
                            unreachable!("named payload")
                        };
                        let fields = Rc::make_mut(&mut xs);
                        for (name, grant) in &tag.named {
                            if let Some(v) = fields.get_mut(name) {
                                *v = enter(std::mem::replace(v, Self::Unit), *grant);
                            }
                        }
                        Self::Record(xs, mobile)
                    }
                    [grant] => enter(v, *grant),
                    grants => {
                        let Self::Tuple(mut xs, mobile) = v else {
                            unreachable!("positional payload")
                        };
                        fields(Rc::make_mut(&mut xs).as_mut_slice(), grants);
                        Self::Tuple(xs, mobile)
                    }
                });
                Self::tagged(tag, x)
            }
            f => match how {
                Movement::Leave(first, end) => f.leave_parameters(first..end),
                Movement::Receive(t, _) | Movement::Pass(t) => match f {
                    Self::Crossed(pair, _) if pair.0 == t.inverse() => Rc::unwrap_or_clone(pair).1,
                    _ => {
                        let source = match how {
                            Movement::Receive(..) => Boundary::Parameter,
                            _ => Boundary::Callback,
                        };
                        Self::Crossed(Rc::new((t, f)), source)
                    }
                },
            },
        }
    }
}

#[inline]
pub(super) fn binary(op: Arithmetic, x: V, y: V) -> Run<V> {
    use Arithmetic::*;
    if let (V::Small(a), V::Small(b)) = (&x, &y) {
        let result = match op {
            Add => a.checked_add(*b),
            Sub => a.checked_sub(*b),
            Mul => a.checked_mul(*b),
            Eq => return Ok(V::Bit(a == b)),
            Less => return Ok(V::Bit(a < b)),
            Greater => return Ok(V::Bit(a > b)),
            Div => None,
        };
        if let Some(n) = result {
            return Ok(V::Small(n));
        }
    }
    if (matches!(x, V::Float(_)) || matches!(y, V::Float(_)))
        && let (Some(a), Some(b)) = (x.exact_real(), y.exact_real())
    {
        return Ok(match op.real(a, b) {
            Value::Float(bits) => V::Float(bits),
            Value::Bit(bit) => V::Bit(bit),
            _ => unreachable!("real arithmetic result"),
        });
    }
    if matches!(op, Eq | Less | Greater)
        && let (Ok(a), Ok(b)) = (x.text(), y.text())
    {
        return Ok(V::Bit(match op {
            Eq => a == b,
            Less => a < b,
            _ => a > b,
        }));
    }
    match (&x, &y, op) {
        (V::CompareReal(a), b, Eq) => a.equal_reals(b).map(V::Bit),
        (V::Dense(a), V::Dense(b), _) => a.binary(op, b),
        (V::Bit(a), V::Bit(b), Eq) => Ok(V::Bit(a == b)),
        (V::Variant(a, _), V::Variant(b, _), Eq) => {
            if a.0.name != b.0.name {
                return Ok(V::Bit(false));
            }
            match (&a.1, &b.1) {
                (None, None) => Ok(V::Bit(true)),
                (Some(x), Some(y)) => binary(Eq, x.clone(), y.clone()),
                _ => Err(Invalid),
            }
        }
        (V::Unit, V::Unit, Eq) => Ok(V::Bit(true)),
        (_, _, Add) if x.is_list() && y.is_list() => x.append(y),
        (_, _, Eq) if x.is_list() && y.is_list() => x.equal(&y).map(V::Bit),
        (V::Struct(..), V::Struct(..), Eq)
        | (V::Tuple(..), V::Tuple(..), Eq)
        | (V::Record(..), V::Record(..), Eq) => x.equal(&y).map(V::Bit),
        _ => wide(op, x.scalar()?, y.scalar()?),
    }
}

fn wide(op: Arithmetic, x: Value, y: Value) -> Run<V> {
    use Arithmetic::*;
    use Value::*;
    let prim = match (&x, &y) {
        (Float(_), _) | (_, Float(_)) => Op::Real(op),
        (Rat(_), _) | (_, Rat(_)) => Op::Rational(op),
        (Text(_), Text(_)) => match op {
            Add => Op::Append,
            Less => Op::TextLess,
            Greater => Op::TextGreater,
            Eq => Op::TextEq,
            _ => return Err(Invalid),
        },
        _ => match op {
            Add => Op::Add,
            Sub => Op::Sub,
            Mul => Op::Mul,
            Div => Op::Div,
            Less => Op::Less,
            Greater => Op::Greater,
            Eq => Op::Eq,
        },
    };
    match prim.apply(x, y).ok_or(Invalid)? {
        Exit::Return(v) => Ok(V::pack(v)),
        Exit::Abort(msg) => Err(RuntimeError::Abort(msg)),
    }
}
