//! §3.2. Immutable chunks (Fresh.ScriptList). Concatenation shares both
//! operands. Indexed reads and loops traverse chunks. Only consumers
//! requiring the entire array request the shared flat cache.
use super::{Slot, Value};
use crate::{
    fatal::{self, Exit},
    interval::Base,
    recursive::branch::Union,
};
use num_bigint::BigInt;
use std::{borrow::Cow, cell::OnceCell, fmt::Write, rc::Rc};

// The element itself is a closure, read only after the ordinary
// indexing rule has checked the logical slice. No index array is built.
struct Positions(usize);

impl fatal::Indexed for Positions {
    type Item = ();

    fn len(&self) -> usize {
        self.0
    }

    fn get(&self, i: usize) -> Option<&()> {
        (i < self.0).then_some(&())
    }
}

mod column;
mod dense;
pub(crate) use dense::{Dense, Linear, Operand};
mod equality;
mod fields;
#[cfg(feature = "syntax")]
pub(crate) use fields::FieldRanges;
mod floats;
mod integers;
mod lines;
#[cfg(feature = "syntax")]
pub(crate) use lines::TextBlock;
mod memo;
mod packed;
use packed::Packed;
mod replace;
pub(super) mod selection;
use selection::Words;
pub(super) mod sum;
pub(crate) use memo::Memo;
mod walk;
pub(super) use walk::Walks;

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Instruction {
    pub to: usize,
    pub cast: Option<Base>,
    pub op: Op,
}

/// §7.6. A constructor in Display keeps its short name, but its
/// payload uses the same quoted strings as a root or a debug marker.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Rendering {
    Display,
    Argument,
    Debug,
}

impl Rendering {
    fn argument(self) -> Self {
        match self {
            Self::Display => Self::Argument,
            mode => mode,
        }
    }
}

/// Each leaf has its own sequence, in declaration order for named
/// records and key order for anonymous records. A nested list
/// contributes one length column followed by its child columns. Equal
/// widths do not imply equal element types or product shapes.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum RowShape {
    Leaf,
    // One private marker per unit preserves length and checked indexing
    // even when a product has no scalar leaves.
    Unit,
    Tuple(Rc<[RowShape]>),
    Record(Option<String>, Rc<[(String, RowShape)]>),
    // Both have a length and a private octet column. Keep their nominal
    // identities distinct from each other and from a list of integers.
    Bytes,
    Path,
    // A private grapheme carries a single string column.
    Char,
    // One length per outer row followed by concatenated child columns.
    List(Rc<RowShape>),
    // The same offsets as a list, but the length is the tag (0 or 1).
    Opt(Rc<RowShape>),
    // Only in a record. Absent fields own no payload and are omitted
    // from rendering, including the separator before the next key.
    OptionalField(Rc<RowShape>),
}

impl RowShape {
    pub(crate) fn width(&self) -> usize {
        match self {
            Self::Leaf | Self::Unit | Self::Char => 1,
            Self::Bytes | Self::Path => 2,
            Self::Tuple(xs) => xs.iter().map(Self::width).sum(),
            // NestedColumns.empty_record_markers. An empty record
            // still owns one private zero per row for checked indexing.
            Self::Record(_, xs) if xs.is_empty() => 1,
            Self::Record(_, xs) => xs.iter().map(|(_, x)| x.width()).sum(),
            Self::List(inner) | Self::Opt(inner) | Self::OptionalField(inner) => 1 + inner.width(),
        }
    }

    pub(crate) fn flat(&self) -> bool {
        match self {
            Self::Leaf | Self::Unit | Self::Char => true,
            Self::Tuple(xs) => xs.iter().all(Self::flat),
            Self::Record(_, xs) => xs.iter().all(|(_, x)| x.flat()),
            Self::List(_) | Self::Opt(_) | Self::OptionalField(_) | Self::Bytes | Self::Path => {
                false
            }
        }
    }

    pub(crate) fn renderable(&self, mode: Rendering) -> bool {
        match self {
            Self::Bytes | Self::Char => false,
            Self::Path => mode != Rendering::Display,
            Self::Leaf | Self::Unit => true,
            Self::List(item) => item.renderable(mode),
            Self::Opt(item) | Self::OptionalField(item) => item.renderable(mode.argument()),
            Self::Tuple(items) => items.iter().all(|x| x.renderable(mode)),
            Self::Record(_, fields) => fields.iter().all(|(_, x)| x.renderable(mode)),
        }
    }

    // Return the outer-space bit needed by an enclosing constructor.
    // Once a child has rendered, the separator can be filled without
    // scanning, copying or reparsing its text.
    fn show<'a>(
        &self,
        out: &mut String,
        columns: &mut [impl Iterator<Item = Cow<'a, Value>>],
        mode: Rendering,
    ) -> Option<bool> {
        let mut row = columns;
        match self {
            Self::Bytes | Self::Char | Self::OptionalField(_) => None,
            Self::Path => {
                let (lengths, items) = row.split_first_mut()?;
                let size = lengths.next()?;
                let Value::Num(n) = size.as_ref() else {
                    return None;
                };
                let data = items.first_mut()?;
                let mut raw = Vec::new();
                for _ in 0..usize::try_from(n).ok()? {
                    let byte = data.next()?;
                    let Value::Num(b) = byte.as_ref() else {
                        return None;
                    };
                    raw.push(u8::try_from(b).ok()?);
                }
                let text = Value::Text(String::from_utf8_lossy(&raw).as_ref().into());
                show(out, &text, true)?;
                Some(false)
            }
            Self::Unit => {
                row.first_mut()?.next()?;
                out.push_str("()");
                Some(false)
            }
            Self::Leaf => {
                show(
                    out,
                    row.first_mut()?.next()?.as_ref(),
                    mode != Rendering::Display,
                )?;
                Some(false)
            }
            Self::Opt(child) => {
                let (tags, items) = row.split_first_mut()?;
                let tag = tags.next()?;
                let Value::Num(n) = tag.as_ref() else {
                    return None;
                };
                if mode == Rendering::Debug {
                    out.push_str("opt::");
                }
                match usize::try_from(n).ok()? {
                    0 => {
                        out.push_str("nil");
                        Some(false)
                    }
                    1 => {
                        out.push_str("just ");
                        let at = out.len() - 1;
                        let grouped = child.show(out, items, mode.argument())?;
                        if grouped {
                            out.replace_range(at..at + 1, "(");
                            out.push(')');
                        }
                        Some(!grouped)
                    }
                    _ => None,
                }
            }
            Self::List(child) => {
                let (lengths, items) = row.split_first_mut()?;
                let size = lengths.next()?;
                let Value::Num(n) = size.as_ref() else {
                    return None;
                };
                out.push('[');
                for i in 0..usize::try_from(n).ok()? {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    child.show(out, items, mode)?;
                }
                out.push(']');
                Some(false)
            }
            Self::Record(owner, fields) => {
                if fields.is_empty() {
                    row.first_mut()?.next()?;
                }
                if let Some(owner) = owner {
                    write!(out, "{} {{ ", owner.rsplit("::").next()?).ok()?;
                } else {
                    out.push('{');
                }
                let mut first = true;
                for (key, x) in fields.iter() {
                    let (field, rest) = row.split_at_mut_checked(x.width())?;
                    row = rest;
                    let (x, field) = if let Self::OptionalField(child) = x {
                        let (presence, values) = field.split_first_mut()?;
                        let count = presence.next()?;
                        let Value::Num(n) = count.as_ref() else {
                            return None;
                        };
                        match usize::try_from(n).ok()? {
                            0 => continue,
                            1 => (child.as_ref(), values),
                            _ => return None,
                        }
                    } else {
                        (x, field)
                    };
                    if !first {
                        out.push_str(", ");
                    }
                    first = false;
                    write!(out, "{key}: ").ok()?;
                    // Anonymous fields use the quoted argument form,
                    // even when the surrounding list uses Display.
                    x.show(
                        out,
                        field,
                        if owner.is_none() {
                            mode.argument()
                        } else {
                            mode
                        },
                    )?;
                }
                out.push_str(if owner.is_some() { " }" } else { "}" });
                Some(owner.is_some())
            }
            Self::Tuple(xs) => {
                out.push('(');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let (field, rest) = row.split_at_mut_checked(x.width())?;
                    x.show(out, field, mode)?;
                    row = rest;
                }
                if xs.len() == 1 {
                    out.push(',');
                }
                out.push(')');
                Some(false)
            }
        }
    }
}

/// Each step changes units from parent rows to child rows. The common
/// matrix case needs just one register and no heap allocation.
pub(crate) type LengthPath = smallvec::SmallVec<[usize; 1]>;

#[derive(Clone, Copy)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum RowWindow {
    Item(usize),
    Replace { index: usize, with: usize },
    Trim(usize, usize),
    Half(bool),
    // Registers holding clipped, half-open bounds in parent rows.
    Slice(usize, usize),
}

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Op {
    Dense(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        Box<dense::Kernel>,
    ),
    Flatten(usize),
    Pack(Vec<usize>),
    // Chosen only after checking the final representation mask.
    PackFloats(Vec<usize>),
    PackInts(Vec<usize>),
    FlattenFloats(usize),
    // A checked, variable-length column of private string inputs.
    Texts(Rc<[std::sync::Arc<str>]>),
    Alias(usize),
    Trim {
        source: usize,
        front: usize,
        back: usize,
    },
    Half {
        source: usize,
        right: bool,
    },
    Midpoint {
        lo: usize,
        hi: usize,
    },
    // Convert a user index within a slice to an absolute position
    // before reading a stored non-scalar element.
    CheckedOffset {
        lo: usize,
        hi: usize,
        key: usize,
    },
    Range(usize, usize),
    Append(usize, usize),
    Concat(Vec<usize>),
    Lengths(Vec<usize>),
    // Viewing a homogeneous record column at an optional-field
    // annotation gives one zero or one per row of its parent.
    FieldPresence {
        source: usize,
        present: bool,
    },
    Select {
        test: usize,
        yes: usize,
        no: usize,
    },
    Read(usize, usize),
    Walk(usize, usize),
    Segment {
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "paths")
        )]
        lengths: LengthPath,
        window: RowWindow,
        values: usize,
    },
    Length(usize),
    Equal {
        left: usize,
        right: usize,
        columns: bool,
        domain: Option<Base>,
    },
    Show(usize, bool),
    ShowRows(Rc<[usize]>, RowShape, Rendering),
    Replace {
        source: usize,
        index: usize,
        item: usize,
        // NumericDispatch.replace_iff. The existing source is already
        // in the destination representation. Convert only the new item.
        widen: Option<Base>,
    },
}

impl Instruction {
    pub(super) fn valid(
        &mut self,
        mask: &impl Fn(usize) -> Option<Union>,
        list: &impl Fn(usize) -> bool,
    ) -> bool {
        let Some(out) = mask(self.to) else {
            return false;
        };
        if self
            .cast
            .is_some_and(|base| !list(self.to) || out != Union::atom(base))
        {
            return false;
        }
        let fits = |m: Union| {
            if self.cast.is_some() {
                m.is_subtype_of(out)
            } else {
                m.subset(out)
            }
        };
        let feeds = |i, vector| list(i) == vector && mask(i).is_some_and(fits);
        let int = Union::atom(Base::Int);
        let input = |i, ty| !list(i) && mask(i).is_some_and(|m| m.subset(ty));
        let sequence = |i| list(i) && mask(i).is_some();
        match &mut self.op {
            Op::Dense(d) => d.prepare(out, list(self.to), mask, list),
            Op::PackInts(_) if out != int => false,
            Op::PackFloats(_) | Op::FlattenFloats(_) if out != Union::atom(Base::Float) => false,
            Op::Flatten(i) | Op::FlattenFloats(i) => {
                if !list(self.to) || !feeds(*i, true) {
                    return false;
                }
                if out == Union::atom(Base::Float) {
                    self.op = Op::FlattenFloats(*i);
                }
                true
            }
            Op::Read(xs, key) | Op::Walk(xs, key) => {
                !list(self.to) && feeds(*xs, true) && input(*key, int)
            }
            Op::Equal {
                left: a,
                right: b,
                columns,
                domain,
            } => {
                let (Some(x), Some(y)) = (mask(*a), mask(*b)) else {
                    return false;
                };
                // Choose once, after the list centers have settled. A
                // vacant payload column has no elements to convert.
                let both = x.join(y);
                *domain = [Base::Int, Base::Rat, Base::Float, Base::Bool, Base::Str]
                    .into_iter()
                    .find(|&base| both.is_subtype_of(Union::atom(base)));
                !list(self.to)
                    && list(*a) == *columns
                    && list(*b) == *columns
                    && Union::atom(Base::Bool).subset(out)
                    && domain.is_some()
            }
            Op::Length(xs) => !list(self.to) && sequence(*xs) && int.subset(out),
            Op::Midpoint { lo, hi } => {
                !list(self.to) && input(*lo, int) && input(*hi, int) && int.subset(out)
            }
            Op::CheckedOffset { lo, hi, key } => {
                !list(self.to)
                    && int.subset(out)
                    && [*lo, *hi, *key].into_iter().all(|i| input(i, int))
            }
            Op::ShowRows(columns, shape, mode) => {
                !list(self.to)
                    && shape.renderable(*mode)
                    && !columns.is_empty()
                    && columns.len() == shape.width()
                    && columns.iter().copied().all(sequence)
                    && Union::atom(Base::Str).subset(out)
            }
            Op::Show(xs, _) => {
                !list(self.to) && sequence(*xs) && Union::atom(Base::Str).subset(out)
            }
            _ if !list(self.to) => false,
            Op::Segment {
                lengths,
                window,
                values,
            } => {
                (!lengths.is_empty()
                    || matches!(window, RowWindow::Replace { .. } | RowWindow::Slice(..)))
                    && lengths
                        .iter()
                        .all(|&i| list(i) && mask(i).is_some_and(|m| m.subset(int)))
                    && match *window {
                        RowWindow::Item(key) => input(key, int),
                        RowWindow::Slice(lo, hi) => input(lo, int) && input(hi, int),
                        RowWindow::Replace { index, with } => {
                            input(index, int) && feeds(with, true)
                        }
                        RowWindow::Trim(..) | RowWindow::Half(_) => true,
                    }
                    && feeds(*values, true)
            }
            Op::Alias(xs) | Op::Trim { source: xs, .. } | Op::Half { source: xs, .. } => {
                feeds(*xs, true)
            }
            Op::Range(a, b) => fits(int) && input(*a, int) && input(*b, int),
            Op::Texts(_) => fits(Union::atom(Base::Str)),
            Op::Pack(xs) | Op::PackFloats(xs) | Op::PackInts(xs) => {
                if !xs.iter().all(|&i| feeds(i, false)) {
                    return false;
                }
                if out == Union::atom(Base::Float) && xs.len() > 1 {
                    self.op = Op::PackFloats(std::mem::take(xs));
                } else if out == int && xs.len() > 1 {
                    self.op = Op::PackInts(std::mem::take(xs));
                }
                true
            }
            Op::Append(a, b) => feeds(*a, true) && feeds(*b, true),
            Op::Concat(ids) => ids.iter().all(|&i| feeds(i, true)),
            Op::Lengths(ids) => fits(int) && ids.iter().copied().all(sequence),
            Op::FieldPresence { source, .. } => fits(int) && sequence(*source),
            Op::Select { test, yes, no } => {
                input(*test, Union::atom(Base::Bool)) && feeds(*yes, true) && feeds(*no, true)
            }
            Op::Replace {
                source,
                index,
                item,
                widen,
            } => {
                *widen = None;
                if !feeds(*source, true) || !input(*index, int) || list(*item) {
                    return false;
                }
                if feeds(*item, false) {
                    return true;
                }
                // A fixed scalar destination accepts only subtypes.
                // Preserve the ordinary mask check for open unions.
                *widen = [Base::Rat, Base::Float].into_iter().find(|&target| {
                    out == Union::atom(target) && mask(*item).is_some_and(|m| m.is_subtype_of(out))
                });
                widen.is_some()
            }
        }
    }

    #[inline]
    fn lookup(&self, walks: &mut Walks, xs: &List, i: usize) -> Option<Value> {
        if matches!(self.op, Op::Walk(..)) {
            walks.at(self.to, xs, i)
        } else {
            walks.read(self.to, xs, i)
        }
    }

    // Check the index once on valid reads, including uncached links.
    // Leave misses to execute for the original checked_index diagnostic.
    #[inline]
    pub(super) fn read_into(
        &self,
        cells: &mut [Slot],
        choices: &mut super::choices::Choices,
        walks: &mut Walks,
    ) -> Option<bool> {
        let (Op::Read(src, key) | Op::Walk(src, key)) = self.op else {
            return Some(false);
        };
        let Slot::List(xs) = cells.get(src)? else {
            return None;
        };
        let Value::Num(index) = &cells.get(key)?.atom()?.value else {
            return None;
        };
        let Ok(i) = usize::try_from(index) else {
            return Some(false);
        };
        if i >= xs.len() {
            return Some(false);
        }
        let root = xs.0.as_deref()?;
        let value = match root {
            Node::Link { flat, .. } if flat.get().is_none() => self.lookup(walks, xs, i)?,
            // A borrowed view would evaluate every line or selected index.
            Node::Lines(_) | Node::Ints(Words::Selected(_)) if matches!(self.op, Op::Walk(..)) => {
                self.lookup(walks, xs, i)?
            }
            Node::Floats(_) | Node::Ints(_) | Node::Fields(_) => root.read(i)?,
            _ if src < self.to => {
                // Save the complete old register file, then borrow the
                // immutable source and reuse the output's integer digits.
                choices.before_write(cells, self.to)?;
                let (before, after) = cells.split_at_mut(self.to);
                let Slot::List(List(Some(root))) = &before[src] else {
                    unreachable!()
                };
                after[0].copy_scalar(root.item(i)?);
                return Some(true);
            }
            _ => root.read(i)?,
        };
        *choices.destination(cells, self.to)? = Slot::scalar(value);
        Some(true)
    }

    pub(super) fn execute(
        &self,
        cells: &[Slot],
        walks: &mut Walks,
        memo: Option<&mut Memo>,
    ) -> Option<Exit<Slot>> {
        let values = |i: usize| Some(&cells.get(i)?.atom()?.value);
        let number = |i| match values(i)? {
            Value::Num(n) => Some(n),
            _ => None,
        };
        let list = |i: usize| match cells.get(i)? {
            Slot::List(xs) => Some(xs),
            _ => None,
        };
        let result = match &self.op {
            Op::Dense(d) => match d.run(list, walks, self.to)? {
                Exit::Return(v) => v,
                Exit::Abort(e) => return Some(Exit::Abort(e)),
            },
            Op::FlattenFloats(i) => Slot::List(list(*i)?.packed()?),
            Op::PackFloats(xs) => {
                let mut data = Vec::with_capacity(xs.len());
                for &i in xs {
                    data.push(values(i)?.real()?);
                }
                Slot::List(List::floats(data))
            }
            Op::Flatten(i) => Slot::List(list(*i)?.flat_column()),
            Op::Alias(xs) => Slot::List(list(*xs)?.clone()),
            Op::Trim {
                source,
                front,
                back,
            } => Slot::List(list(*source)?.trim(*front, *back)?),
            Op::Half { source, right } => {
                let xs = list(*source)?;
                let mid = xs.len() / 2;
                Slot::List(if *right {
                    xs.trim(mid, 0)?
                } else {
                    xs.trim(0, xs.len() - mid)?
                })
            }
            Op::Midpoint { lo, hi } => {
                // BigInt addition is exact. An arithmetic shift rounds down.
                Slot::scalar(Value::Num((number(*lo)? + number(*hi)?) >> 1usize))
            }
            Op::CheckedOffset { lo, hi, key } => {
                let lo = number(*lo)?;
                let len = usize::try_from(number(*hi)? - lo).ok()?;
                let key = number(*key)?;
                return Some(
                    fatal::checked_index(&Positions(len), key)
                        .map(|_| Slot::scalar(Value::Num(lo + key))),
                );
            }
            Op::Texts(xs) => Slot::List(List::leaf(xs.iter().cloned().map(Value::Text).collect())),
            Op::Pack(xs) if xs.len() == 1 => {
                let x = values(xs[0])?;
                Slot::List(match memo {
                    Some(m) => m.one(x),
                    None => List::one(x.clone()),
                })
            }
            Op::Pack(xs) | Op::PackInts(xs) => Slot::List(
                if let Some(m) = memo
                    && (2..=memo::MAX_ITEMS).contains(&xs.len())
                {
                    let mut items = smallvec::SmallVec::<[&Value; memo::MAX_ITEMS]>::new();
                    for &i in xs {
                        items.push(values(i)?);
                    }
                    m.chunk(items.iter().copied())
                } else if matches!(self.op, Op::PackInts(_))
                    && let Some(words) = xs.iter().map(|&i| integers::word(values(i)?)).collect()
                {
                    List::ints(words)
                } else {
                    List::leaf(
                        xs.iter()
                            .map(|i| values(*i).cloned())
                            .collect::<Option<_>>()?,
                    )
                },
            ),
            Op::Range(a, b) => Slot::List(List::range(number(*a)?, number(*b)?)),
            Op::Append(a, b) => {
                let (xs, ys) = (list(*a)?, list(*b)?);
                Slot::List(match memo {
                    Some(m) => m.append(xs, ys)?,
                    None => xs.append(ys)?,
                })
            }
            Op::Concat(ids) => Slot::List(column::concat(self.to, ids, list, memo)?),
            Op::Select { test, yes, no } => {
                let Value::Bit(flag) = values(*test)? else {
                    return None;
                };
                Slot::List(list(if *flag { *yes } else { *no })?.clone())
            }
            Op::Read(xs, key) | Op::Walk(xs, key) => {
                let xs = list(*xs)?;
                let key = number(*key)?;
                if let Ok(i) = usize::try_from(key)
                    && i < xs.len()
                {
                    Slot::scalar(self.lookup(walks, xs, i)?)
                } else {
                    return Some(fatal::checked_index(xs, key).map(|v| Slot::scalar(v.clone())));
                }
            }
            Op::Segment {
                lengths,
                window,
                values,
            } => {
                let rows = list(*lengths.first().unwrap_or(values))?;
                let mut span = match *window {
                    RowWindow::Item(index) | RowWindow::Replace { index, .. } => {
                        let key = number(index)?;
                        // Only the position is needed. Borrowing a width here
                        // would expand the entire packed length column.
                        if let Exit::Abort(msg) = fatal::checked_index(&Positions(rows.len()), key)
                        {
                            return Some(Exit::Abort(msg));
                        }
                        let pos = usize::try_from(key).ok()?;
                        pos..pos + 1
                    }
                    RowWindow::Trim(front, back) => front..rows.len().checked_sub(back)?,
                    RowWindow::Slice(lo, hi) => {
                        usize::try_from(number(lo)?).ok()?..usize::try_from(number(hi)?).ok()?
                    }
                    RowWindow::Half(true) => rows.len() / 2..rows.len(),
                    RowWindow::Half(false) => 0..rows.len() / 2,
                };
                for (depth, &sizes) in lengths.iter().enumerate() {
                    span = walks.segment(self.to, depth, list(sizes)?, span)?;
                }
                let std::ops::Range { start, end } = span;
                let source = list(*values)?;
                if let RowWindow::Replace { with, .. } = *window {
                    let before = source.trim(0, source.len().checked_sub(start)?)?;
                    let after = source.trim(end, 0)?;
                    let updated = before.append(list(with)?)?.append(&after)?;
                    return Some(Exit::Return(Slot::List(updated)));
                }
                if matches!(window, RowWindow::Slice(..))
                    || matches!(
                        source.0.as_deref(),
                        Some(Node::Floats(_) | Node::Ints(_) | Node::Fields(_))
                    )
                {
                    return Some(Exit::Return(Slot::List(
                        source.trim(start, source.len().checked_sub(end)?)?,
                    )));
                }
                let items = source.slice().get(start..end)?;
                Slot::List(match memo {
                    Some(m) => m.chunk(items.iter()),
                    None => List::leaf(items.to_vec()),
                })
            }
            Op::Equal {
                left: a,
                right: b,
                columns,
                domain,
            } => {
                let domain = (*domain)?;
                Slot::scalar(Value::Bit(if *columns {
                    list(*a)?.equal(list(*b)?, domain)?
                } else {
                    equality::items(values(*a)?, values(*b)?, domain)?
                }))
            }
            Op::Length(xs) => Slot::scalar(Value::Num(BigInt::from(list(*xs)?.len()))),
            Op::FieldPresence { source, present } => {
                Slot::List(List::leaf(vec![
                    Value::Num(BigInt::from(u8::from(*present)));
                    list(*source)?.len()
                ]))
            }
            Op::Lengths(ids) => Slot::List(List::leaf(
                ids.iter()
                    .map(|&i| Some(Value::Num(BigInt::from(list(i)?.len()))))
                    .collect::<Option<_>>()?,
            )),
            Op::ShowRows(columns, shape, mode) => {
                let mut fields = columns
                    .iter()
                    .map(|&i| Some(list(i)?.display_values()))
                    .collect::<Option<Vec<_>>>()?;
                let rows = list(*columns.first()?)?.len();
                let mut out = String::from("[");
                for row in 0..rows {
                    if row > 0 {
                        out.push_str(", ");
                    }
                    shape.show(&mut out, &mut fields, *mode)?;
                }
                if fields.iter_mut().any(|it| it.next().is_some()) {
                    return None;
                }
                out.push(']');
                Slot::scalar(Value::Text(out.into()))
            }
            Op::Show(xs, debug) => {
                let mut out = String::from("[");
                for (i, x) in list(*xs)?.display_values().enumerate() {
                    if i > 0 {
                        out.push_str(", ")
                    }
                    show(&mut out, &x, *debug)?;
                }
                out.push(']');
                Slot::scalar(Value::Text(out.into()))
            }
            Op::Replace {
                source,
                index,
                item,
                widen,
            } => {
                let xs = list(*source)?;
                let key = number(*index)?;
                // A successful borrowed lookup would force a packed leaf's
                // entire Value view before every point update.
                let Some(i) = usize::try_from(key).ok().filter(|&i| i < xs.len()) else {
                    let Exit::Abort(msg) = fatal::checked_index(xs, key) else {
                        return None;
                    };
                    return Some(Exit::Abort(msg));
                };
                let converted;
                let mut value = values(*item)?;
                if let Some(base) = widen {
                    converted = value.clone().convert(*base)?;
                    value = &converted;
                }
                if let Some(Node::Floats(data)) = xs.0.as_deref()
                    && let Value::Float(bits) = value
                {
                    let mut copy = data.to_vec();
                    copy[i] = f64::from_bits(*bits);
                    return Some(Exit::Return(Slot::List(List::floats(copy))));
                }
                Slot::List(xs.replace(i, value)?)
            }
        };
        let result = match (self.cast, result) {
            (Some(ty), Slot::List(xs)) => Slot::List(xs.convert(ty)?),
            (_, result) => result,
        };
        Some(Exit::Return(result))
    }
}

fn show(out: &mut String, value: &Value, debug: bool) -> Option<()> {
    match value {
        Value::Text(s) if debug => write!(out, "{s:?}").ok(),
        _ => write!(out, "{value}").ok(),
    }
}

#[derive(Clone, Default)]
pub(super) struct List(Option<Rc<Node>>);

// A pattern can repeatedly consume just one item. Keep a subrange
// of a leaf without copying its remaining values on each match.
struct Chunk {
    items: Rc<[Value]>,
    range: std::ops::Range<usize>,
}

impl std::ops::Deref for Chunk {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.items[self.range.clone()]
    }
}

// Document fields can be long chains of single appends. A shortcut
// points into the deeper child, with an offset in the current list.
// It is an optional index only; no element or backing array is copied.
struct Shortcut {
    base: usize,
    child: List,
}

enum Node {
    // A singleton (in particular [x] + xs) needs only the node allocation.
    One(Value),
    Leaf(Chunk),
    Floats(Packed<f64>),
    Ints(Words),
    Lines(lines::Lines),
    Fields(Box<fields::Fields>),
    Link {
        len: usize,
        height: u32,
        skip: Option<Box<Shortcut>>,
        left: List,
        right: List,
        flat: OnceCell<Box<[Value]>>,
    },
}

impl List {
    pub(super) fn one(value: Value) -> Self {
        Self(Some(Rc::new(Node::One(value))))
    }

    pub(super) fn leaf(mut items: Vec<Value>) -> Self {
        if items.len() == 1 {
            return Self::one(items.pop().unwrap());
        }
        Self((!items.is_empty()).then(|| {
            Rc::new(Node::Leaf(Chunk {
                range: 0..items.len(),
                items: items.into(),
            }))
        }))
    }

    pub(super) fn len(&self) -> usize {
        match self.0.as_deref() {
            None => 0,
            Some(Node::One(_)) => 1,
            Some(Node::Leaf(xs)) => xs.len(),
            Some(Node::Floats(xs)) => xs.len(),
            Some(Node::Ints(xs)) => xs.len(),
            Some(Node::Lines(xs)) => xs.len,
            Some(Node::Fields(xs)) => xs.len,
            Some(Node::Link { len, .. }) => *len,
        }
    }

    fn height(&self) -> u32 {
        match self.0.as_deref() {
            Some(Node::Link { height, .. }) => *height,
            _ => 0,
        }
    }

    // At heights divisible by 2^k, skip up to 2^k links. Every
    // intermediate path remains available to sparse indexing and trim.
    // Reuse earlier skips to construct a longer one. The minimum step
    // keeps short lists and large packed columns free of extra nodes.
    fn shortcut(&self, other: &Self, height: u32) -> Option<Box<Shortcut>> {
        if height < 64 || height % 8 != 0 {
            return None;
        }
        let goal = height - (1 << height.trailing_zeros().min(16));
        let (mut base, mut child) = if self.height() >= other.height() {
            (0, self)
        } else {
            (self.len(), other)
        };
        while child.height() > goal {
            let Some(Node::Link {
                left, right, skip, ..
            }) = child.0.as_deref()
            else {
                return None;
            };
            if let Some(s) = skip
                && s.child.height() >= goal
            {
                base += s.base;
                child = &s.child;
            } else if left.height() >= right.height() {
                child = left;
            } else {
                base += left.len();
                child = right;
            }
        }
        Some(Box::new(Shortcut {
            base,
            child: child.clone(),
        }))
    }

    fn append(&self, other: &Self) -> Option<Self> {
        if self.0.is_none() {
            return Some(other.clone());
        }
        if other.0.is_none() {
            return Some(self.clone());
        }
        let len = self.len().checked_add(other.len())?;
        let height = self.height().max(other.height()).saturating_add(1);
        Some(Self(Some(Rc::new(Node::Link {
            len,
            height,
            skip: self.shortcut(other, height),
            left: self.clone(),
            right: other.clone(),
            flat: OnceCell::new(),
        }))))
    }

    // Retain whole subtrees in the middle. Traverse only the two
    // boundaries, iteratively even for a deep chain of appends.
    fn trim(&self, front: usize, back: usize) -> Option<Self> {
        let end = self.len().checked_sub(back)?;
        if front > end {
            return None;
        }
        let mut out = Self::default();
        let mut pending = smallvec::SmallVec::<[(&List, usize, usize); 4]>::new();
        pending.push((self, front, end));
        while let Some((xs, start, end)) = pending.pop() {
            if start == end {
                continue;
            }
            if start == 0 && end == xs.len() {
                out = out.append(xs)?;
                continue;
            }
            match xs.0.as_deref()? {
                Node::One(_) => unreachable!("nonempty proper subrange of one item"),
                Node::Ints(xs) => {
                    let part = Node::Ints(Words::Stored(xs.part(start..end)));
                    out = out.append(&Self(Some(Rc::new(part))))?;
                }
                Node::Floats(xs) => {
                    let part = Node::Floats(xs.part(start..end));
                    out = out.append(&Self(Some(Rc::new(part))))?;
                }
                Node::Fields(xs) => {
                    out = out.append(&xs.window(start, 1, end - start))?;
                }
                Node::Lines(lines) => {
                    let part = Chunk {
                        items: lines.values().clone(),
                        range: start..end,
                    };
                    out = out.append(&Self(Some(Rc::new(Node::Leaf(part)))))?;
                }
                Node::Leaf(chunk) => {
                    let start = chunk.range.start + start;
                    let end = chunk.range.start + end;
                    let part = Chunk {
                        items: chunk.items.clone(),
                        range: start..end,
                    };
                    out = out.append(&Self(Some(Rc::new(Node::Leaf(part)))))?;
                }
                Node::Link { left, right, .. } => {
                    let n = left.len();
                    if end > n {
                        pending.push((right, start.saturating_sub(n), end - n));
                    }
                    if start < n {
                        pending.push((left, start, end.min(n)));
                    }
                }
            }
        }
        Some(out)
    }

    fn convert(self, target: Base) -> Option<Self> {
        // A monomorphic annotation fixes the element representation at
        // construction. All aliases then observe the same widening.
        if !matches!(target, Base::Rat | Base::Float) {
            return Some(self);
        }
        if target == Base::Float {
            return self.packed();
        }
        let items = self.slice();
        if items.iter().all(|x| x.kind() == target) {
            return Some(self);
        }
        Some(Self::leaf(
            items
                .iter()
                .map(|v| v.clone().convert(target))
                .collect::<Option<_>>()?,
        ))
    }

    // A joined or nested column can mix tagged and packed leaves. Walk
    // them in order and construct at most one temporary scalar at a time.
    fn display_values(&self) -> impl Iterator<Item = Cow<'_, Value>> {
        self.leaves().flat_map(|leaf| {
            let (items, packed, ints): (&[Value], &[f64], &[i64]) = match leaf {
                Node::Floats(xs) => (&[], xs, &[]),
                Node::Ints(xs) => (&[], &[], xs),
                _ => (leaf.chunk(), &[], &[]),
            };
            items
                .iter()
                .map(Cow::Borrowed)
                .chain(packed.iter().map(|&x| Cow::Owned(Value::float(x))))
                .chain(ints.iter().map(|&x| Cow::Owned(Value::Num(x.into()))))
        })
    }

    pub(super) fn slice(&self) -> &[Value] {
        match self.0.as_deref() {
            None => &[],
            Some(Node::One(v)) => std::slice::from_ref(v),
            Some(Node::Leaf(xs)) => xs,
            Some(Node::Floats(xs)) => xs.view(),
            Some(Node::Ints(xs)) => xs.view(),
            Some(Node::Lines(xs)) => xs.values(),
            Some(Node::Fields(xs)) => xs.values(),
            Some(Node::Link { len, flat, .. }) => flat.get_or_init(|| {
                let mut out = Vec::with_capacity(*len);
                for leaf in self.leaves() {
                    match leaf {
                        Node::Ints(xs) => out.extend(xs.iter().map(|&x| Value::Num(x.into()))),
                        Node::Floats(xs) => out.extend(xs.iter().copied().map(Value::float)),
                        _ => out.extend_from_slice(leaf.chunk()),
                    }
                }
                debug_assert_eq!(out.len(), *len);
                out.into_boxed_slice()
            }),
        }
    }
}

impl fatal::Indexed for List {
    type Item = Value;

    fn len(&self) -> usize {
        List::len(self)
    }

    fn get(&self, i: usize) -> Option<&Value> {
        let (node, offset) = self.seek(i)?;
        node.item(offset)
    }
}

impl Node {
    fn read(&self, i: usize) -> Option<Value> {
        match self {
            Self::Fields(xs) => Some(Value::Text(xs.get(i)?.into())),
            Self::Floats(xs) => xs.get(i).copied().map(Value::float),
            Self::Ints(xs) => xs.get(i).map(|&x| Value::Num(x.into())),
            _ => self.item(i).cloned(),
        }
    }

    fn item(&self, i: usize) -> Option<&Value> {
        match self {
            Self::One(v) => (i == 0).then_some(v),
            Self::Leaf(xs) => xs.get(i),
            Self::Lines(xs) => (i < xs.len).then(|| &xs.values()[i]),
            Self::Fields(xs) => (i < xs.len).then(|| &xs.values()[i]),
            Self::Ints(xs) => (i < xs.len()).then(|| &xs.view()[i]),
            Self::Floats(xs) => (i < xs.len()).then(|| &xs.view()[i]),
            Self::Link { flat, .. } => flat.get()?.get(i),
        }
    }
}

impl List {
    // ScriptList.Chunk.seek_exact. Either stop at a leaf or at a node
    // with a completed, immutable flat cache.
    fn seek(&self, mut i: usize) -> Option<(&Rc<Node>, usize)> {
        let mut node = self.0.as_ref()?;
        while let Node::Link {
            left,
            right,
            flat,
            skip,
            ..
        } = node.as_ref()
        {
            if flat.get().is_some() {
                break;
            }
            if let Some(s) = skip
                && i >= s.base
                && i - s.base < s.child.len()
            {
                i -= s.base;
                node = s.child.0.as_ref()?;
                continue;
            }
            let n = left.len();
            node = if i < n {
                left.0.as_ref()?
            } else {
                i -= n;
                right.0.as_ref()?
            };
        }
        Some((node, i))
    }
}

// A long chain of appends must not use the native stack to release it.
// Stop at a shared subtree. Its last owner will reclaim it later.
impl Drop for List {
    fn drop(&mut self) {
        let Some(mut node) = self.0.take() else {
            return;
        };
        // Shared roots, including memo hits, cannot release a subtree.
        if Rc::strong_count(&node) > 1 {
            return;
        }
        let mut todo = smallvec::SmallVec::<[Rc<Node>; 4]>::new();
        loop {
            if let Ok(Node::Link {
                mut left,
                mut right,
                ..
            }) = Rc::try_unwrap(node)
            {
                if let Some(r) = right.0.take() {
                    todo.push(r)
                }
                if let Some(l) = left.0.take() {
                    node = l;
                    continue;
                }
            }
            let Some(next) = todo.pop() else { return };
            node = next;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_reads_agree_with_cursor_and_leave_failures_untouched() {
        let first = List::one(Value::Num(9.into()));
        let second = List::leaf(vec![Value::Text("乙".into()), Value::Num(3.into())]);
        let tree = first.append(&second).unwrap();
        for op in [Op::Walk(0, 1), Op::Read(0, 1)] {
            let mut choices = super::super::choices::Choices::default();
            let mut walks = Walks::default();
            let mut direct = Walks::default();
            for to in [1, 2] {
                let inst = Instruction {
                    op: op.clone(),
                    to,
                    cast: None,
                };
                for xs in [
                    &first,
                    &second,
                    &tree,
                    &List::default(),
                    &List::floats(vec![-0.0, 0.25]),
                    &List::ints(vec![i64::MIN, 16]),
                ] {
                    for key in [-1, 0, 1, 2, 3] {
                        let mut cells = [
                            Slot::List(xs.clone()),
                            Slot::scalar(Value::Num(key.into())),
                            Slot::scalar(Value::Num(7.into())),
                        ];
                        let before = cells[to].atom().unwrap().value.clone();
                        let expected = inst.execute(&cells, &mut walks, None).unwrap();
                        let handled = inst
                            .read_into(&mut cells, &mut choices, &mut direct)
                            .unwrap();
                        let actual = &cells[to].atom().unwrap().value;
                        if handled {
                            let Exit::Return(result) = expected else {
                                panic!("lost an abort")
                            };
                            assert_eq!(actual, &result.atom().unwrap().value);
                        } else {
                            assert_eq!(actual, &before);
                            assert!(matches!(expected, Exit::Abort(_)));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn only_a_nonsequential_seek_forces_the_selected_index_column() {
        let xs = List::ints(vec![4, 2, 4, 1, 4, 1])
            .select_rows(6, selection::Comparison::Equal, Value::Num(4.into()))
            .unwrap();
        let mut choices = super::super::choices::Choices::default();
        let mut walks = Walks::default();
        let inst = Instruction {
            op: Op::Walk(0, 1),
            to: 1,
            cast: None,
        };
        let mut cells = [Slot::List(xs), Slot::scalar(Value::Bit(false))];
        let (_, (_, views)) = super::super::Step::selected_counts(|| {
            for i in [0, 1, 2, 0, 1, 2] {
                cells[1] = Slot::scalar(Value::Num(i.into()));
                assert_eq!(
                    inst.read_into(&mut cells, &mut choices, &mut walks),
                    Some(true)
                );
                assert_eq!(cells[1].atom().unwrap().value, Value::Num((2 * i).into()));
            }
        });
        assert_eq!(views, 0);
        // Starting again at row one is a seek in the filtered column.
        let (_, (_, views)) = super::super::Step::selected_counts(|| {
            for i in [1, 0, 2] {
                cells[1] = Slot::scalar(Value::Num(i.into()));
                assert_eq!(
                    inst.read_into(&mut cells, &mut choices, &mut walks),
                    Some(true)
                );
                assert_eq!(cells[1].atom().unwrap().value, Value::Num((2 * i).into()));
            }
        });
        assert_eq!(views, 1);
    }

    #[test]
    fn valid_reads_may_overwrite_their_input_and_misses_preserve_it() {
        let mut choices = super::super::choices::Choices::default();
        let mut walks = Walks::default();
        let left = List::ints((0..22).collect());
        let right = List::floats(vec![-0.0; 19]);
        let xs = left.append(&right).unwrap();
        let Some(root) = &xs.0 else { unreachable!() };
        for op in [Op::Read(0, 1), Op::Walk(0, 1)] {
            let inst = Instruction {
                op,
                to: 0,
                cast: None,
            };
            for (i, value) in [
                (21, Value::Num(21.into())),
                (22, Value::float(-0.0)),
                (40, Value::float(-0.0)),
                (0, Value::Num(0.into())),
            ] {
                let mut cells = [Slot::List(xs.clone()), Slot::scalar(Value::Num(i.into()))];
                assert_eq!(
                    inst.read_into(&mut cells, &mut choices, &mut walks),
                    Some(true)
                );
                assert_eq!(cells[0].atom().unwrap().value, value);
            }
            for index in [
                BigInt::from(-1),
                BigInt::from(41),
                BigInt::from(1) << 130usize,
            ] {
                let mut cells = [Slot::List(xs.clone()), Slot::scalar(Value::Num(index))];
                assert_eq!(
                    inst.read_into(&mut cells, &mut choices, &mut walks),
                    Some(false)
                );
                let Slot::List(List(Some(old))) = &cells[0] else {
                    panic!("changed input")
                };
                assert!(Rc::ptr_eq(root, old));
                assert!(matches!(
                    inst.execute(&cells, &mut walks, None),
                    Some(Exit::Abort(_))
                ));
            }
            assert_eq!(xs.slice().len(), 41);
        }
    }

    #[test]
    fn halves_and_packed_ranges_split_at_the_same_offset() {
        let leaf = List::leaf((0..5).map(|i| Value::Num(i.into())).collect());
        let xs = leaf.append(&leaf).unwrap();
        let lo = BigInt::from(1) << 80usize;
        let mut walks = Walks::default();
        for len in 0..=xs.len() {
            let cells = [
                Slot::List(xs.trim(0, xs.len() - len).unwrap()),
                Slot::scalar(Value::Num(lo.clone())),
                Slot::scalar(Value::Num(&lo + len)),
            ];
            let mut run = |op| {
                let inst = Instruction {
                    to: 3,
                    cast: None,
                    op,
                };
                let Some(Exit::Return(result)) = inst.execute(&cells, &mut walks, None) else {
                    panic!("split failed")
                };
                result
            };
            let mid = run(Op::Midpoint { lo: 1, hi: 2 });
            assert_eq!(mid.atom().unwrap().value, Value::Num(&lo + len / 2));
            let (left, right) = xs.slice()[..len].split_at(len / 2);
            for (right, expected) in [(false, left), (true, right)] {
                let Slot::List(part) = run(Op::Half { source: 0, right }) else {
                    panic!("expected a list")
                };
                assert_eq!(part.slice(), expected);
            }
        }
    }

    #[test]
    fn a_middle_view_shares_partial_leaves_and_complete_subtrees() {
        let values = List::leaf((0..8).map(|i| Value::Num(i.into())).collect());
        let pair = values.append(&values).unwrap();
        let joined = pair.append(&values).unwrap();
        let mid = joined.trim(6, 6).unwrap();
        assert_eq!(mid.len(), 12);
        let chunks = mid.chunks().collect::<Vec<_>>();
        assert_eq!(chunks.len(), 3);
        for (part, source) in
            chunks
                .iter()
                .zip([&values.slice()[6..], values.slice(), &values.slice()[..2]])
        {
            assert!(std::ptr::eq(*part, source));
        }
        let all = joined.slice();
        for start in 0..=all.len() {
            for end in start..=all.len() {
                assert_eq!(
                    joined.trim(start, all.len() - end).unwrap().slice(),
                    &all[start..end]
                );
            }
        }
        assert!(joined.trim(13, 12).is_none());
    }

    #[test]
    fn sparse_lookup_visits_only_one_path_without_populating_the_cache() {
        let mut xs = List::leaf(vec![Value::Bit(false), Value::Bit(true)]);
        for _ in 0..28 {
            xs = xs.append(&xs).unwrap();
        }
        let n = xs.len();
        assert_eq!(n, 1 << 29);
        for i in [0, 1, 249, n / 2, n - 1] {
            assert_eq!(
                fatal::checked_index(&xs, &BigInt::from(i)),
                Exit::Return(&Value::Bit(i % 2 == 1))
            );
        }
        assert!(matches!(fatal::checked_index(&xs,&BigInt::from(n)),
            Exit::Abort(m) if m.as_ref()=="index 536870912 out of bounds for length 536870912"));
        let Node::Link { flat, .. } = xs.0.as_deref().unwrap() else {
            panic!("missing branch")
        };
        assert!(flat.get().is_none());
    }

    #[test]
    fn sparse_reads_of_mixed_appends_match_the_flat_sequence() {
        let mut xs = List::default();
        let mut plain = std::collections::VecDeque::new();
        for i in 0..5081 {
            let value = Value::Num(i.into());
            let item = List::one(value.clone());
            if i % 7 < 3 {
                xs = item.append(&xs).unwrap();
                plain.push_front(value);
            } else {
                xs = xs.append(&item).unwrap();
                plain.push_back(value);
            }
        }
        for (i, v) in plain.iter().enumerate() {
            let (node, offset) = xs.seek(i).unwrap();
            assert_eq!(node.item(offset), Some(v));
        }
        let part = xs.trim(71, 263).unwrap();
        assert_eq!(part.slice(), &plain.make_contiguous()[71..5081 - 263]);
    }

    #[test]
    fn skewed_shared_chunks_materialize_once_and_release_iteratively() {
        let mut xs = List::default();
        let item = List::leaf(vec![Value::Bit(true)]);
        for _ in 0..50_000 {
            xs = xs.append(&item).unwrap();
        }
        let alias = xs.clone();
        assert_eq!(xs.len(), 50_000);
        assert!(xs.slice().iter().all(|x| matches!(x, Value::Bit(true))));
        assert!(std::ptr::eq(xs.slice(), alias.slice()));
    }
}

#[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
mod paths {
    use super::LengthPath;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub(super) fn serialize<S: Serializer>(path: &LengthPath, s: S) -> Result<S::Ok, S::Error> {
        path.as_slice().serialize(s)
    }

    pub(super) fn deserialize<'a, D: Deserializer<'a>>(d: D) -> Result<LengthPath, D::Error> {
        Vec::<usize>::deserialize(d).map(LengthPath::from_vec)
    }
}
