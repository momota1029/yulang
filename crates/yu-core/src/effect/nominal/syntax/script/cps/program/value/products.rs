//! A list tail shares its storage. Literal integer ranges also implement
//! the element and length operations, without expanding to individual V's.
use super::*;

impl V {
    pub(in super::super) fn integer(&self) -> Run<BigInt> {
        match self {
            V::Small(n) => Ok((*n).into()),
            V::Scalar(v) if let Value::Num(n) = v.as_ref() => Ok(n.clone()),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn sequence(self) -> Run<V> {
        match self {
            Self::List(..) => Ok(self),
            Self::Range(span) => {
                let end = span.end.as_ref().ok_or(Invalid)?;
                let len = (end - &span.first + usize::from(span.inclusive)).max(0.into());
                Ok(Self::List(
                    0,
                    Rc::new(Sequence::Range {
                        first: span.first.clone(),
                        len: usize::try_from(len).map_err(|_| Invalid)?,
                    }),
                ))
            }
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn len(&self) -> Run<usize> {
        match self {
            Self::Tuple(xs, _) => Ok(xs.len()),
            Self::List(skip, data) => Ok(data.len() - *skip as usize),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn at(&self, pos: usize) -> Run<V> {
        match self {
            Self::Tuple(xs, _) => xs.get(pos).cloned().ok_or(Invalid),
            Self::List(skip, data) => data.get((*skip as usize).checked_add(pos).ok_or(Invalid)?),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn index(&self, value: &V) -> Run<V> {
        self.at(self.checked_index(value)?)
    }

    pub(in super::super) fn checked_index(&self, value: &V) -> Run<usize> {
        let pos = value.integer()?;
        let len = self.len()?;
        if let Ok(i) = usize::try_from(&pos)
            && i < len
        {
            Ok(i)
        } else {
            Err(RuntimeError::Abort(
                format!("index {pos} out of bounds for length {len}").into(),
            ))
        }
    }

    pub(in super::super) fn project(self, key: &Projection) -> Run<V> {
        match (key, self) {
            (Projection::Tag(key), Self::Variant(tag, _)) => Ok(Self::Bit(&tag.0.name == key)),
            (Projection::Payload, Self::Variant(tag, _)) => tag.1.clone().ok_or(Invalid),
            (Projection::Length, x) => {
                Ok(Self::Small(i64::try_from(x.len()?).map_err(|_| Invalid)?))
            }
            (Projection::Item(i), x) => x.at(*i),
            (Projection::FromEnd(n), x) => x.at(x.len()?.checked_sub(*n).ok_or(Invalid)?),
            (Projection::Rest(start, end), Self::List(skip, xs)) => {
                let start = skip as usize + start;
                let end = xs.len().checked_sub(*end).ok_or(Invalid)?;
                if end < start {
                    return Err(Invalid);
                }
                if end == xs.len()
                    && let Ok(offset) = u32::try_from(start)
                {
                    return Ok(Self::List(offset, xs));
                }
                let items = (start..end).map(|i| xs.get(i)).collect::<Run<_>>()?;
                Ok(Self::flat(items))
            }
            (Projection::Named(name), Self::Record(r, _)) => r.get(name).cloned().ok_or(Invalid),
            (Projection::Has(name), Self::Record(r, _)) => Ok(Self::Bit(r.contains_key(name))),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn flat(items: VecDeque<Self>) -> V {
        let kind = items
            .iter()
            .map(Elements::of)
            .reduce(Elements::join)
            .unwrap_or(Elements::Plain);
        Self::list(items, kind)
    }

    pub(in super::super) fn single(item: V) -> Self {
        let kind = Elements::of(&item);
        Self::List(0, Rc::new(Sequence::One(item, kind)))
    }

    pub(in super::super) fn list(items: VecDeque<V>, kind: Elements) -> Self {
        Self::List(0, Rc::new(Sequence::Flat(items, kind)))
    }

    // Recover unique storage on a dead intermediate. A retained version
    // (e.g. on a second resumption) continues to point at the old deque.
    pub(in super::super) fn into_flat(self) -> Run<(VecDeque<V>, Elements)> {
        let Self::List(skip, items) = self else {
            return Err(Invalid);
        };
        let skip = skip as usize;
        match Rc::try_unwrap(items) {
            Ok(Sequence::Flat(mut xs, kind)) => {
                xs.drain(..skip);
                Ok((xs, kind))
            }
            Ok(xs) => xs.materialize(skip),
            Err(xs) => xs.materialize(skip),
        }
    }

    pub(in super::super) fn append(mut self, right: V) -> Run<V> {
        if self.len()? == 0 {
            return Ok(right);
        }
        if right.len()? == 0 {
            return Ok(self);
        }
        if let Self::List(skip, xs) = &mut self
            && let Some(data) = Rc::get_mut(xs)
        {
            if let Sequence::One(item, kind) = data {
                let mut items = VecDeque::with_capacity(4);
                items.push_back(std::mem::replace(item, V::Unit));
                *data = Sequence::Flat(items, *kind);
            }
            if let Sequence::Flat(items, kind) = data {
                items.drain(..*skip as usize);
                *skip = 0;
                Self::extend(items, kind, right)?;
                return Ok(self);
            }
        }
        let (mut items, mut kind) = self.into_flat()?;
        Self::extend(&mut items, &mut kind, right)?;
        Ok(Self::list(items, kind))
    }

    fn extend(items: &mut VecDeque<V>, kind: &mut Elements, right: V) -> Run<()> {
        if right.len()? == 1 {
            let v = right.at(0)?;
            kind.add(&v, items.is_empty());
            items.push_back(v);
        } else {
            let (right, other) = right.into_flat()?;
            *kind = kind.join(other);
            items.extend(right);
        }
        Ok(())
    }

    pub(super) fn equal(&self, other: &Self) -> Run<bool> {
        let same = |x: &V, y: &V| binary(Arithmetic::Eq, x.clone(), y.clone())?.bit();
        match (self, other) {
            (Self::Record(a, _), Self::Record(b, _)) => {
                if a.len() != b.len() {
                    return Ok(false);
                }
                for (key, x) in a.iter() {
                    let Some(y) = b.get(key) else {
                        return Ok(false);
                    };
                    if !same(x, y)? {
                        return Ok(false);
                    }
                }
            }
            _ => {
                let n = self.len()?;
                if n != other.len()? {
                    return Ok(false);
                }
                for i in 0..n {
                    if !same(&self.at(i)?, &other.at(i)?)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    pub(super) fn render_product(&self, out: &mut impl std::fmt::Write, quoted: bool) -> Run<()> {
        let put = |r: std::fmt::Result| r.map_err(|_| Invalid);
        match self {
            Self::Tuple(..) | Self::List(..) => {
                let tuple = matches!(self, Self::Tuple(..));
                let n = self.len()?;
                put(out.write_char(if tuple { '(' } else { '[' }))?;
                for i in 0..n {
                    if i != 0 {
                        put(out.write_str(", "))?;
                    }
                    self.at(i)?.render(out, quoted)?;
                }
                if tuple && n == 1 {
                    put(out.write_char(','))?;
                }
                put(out.write_char(if tuple { ')' } else { ']' }))
            }
            Self::Variant(tag, _) => {
                put(out.write_str(tag.0.name.rsplit("::").next().ok_or(Invalid)?))?;
                if let Some(x) = &tag.1 {
                    put(out.write_char(' '))?;
                    x.render(out, true)?;
                }
                Ok(())
            }
            Self::Record(fields, _) => {
                put(out.write_char('{'))?;
                for (i, (key, x)) in fields.iter().enumerate() {
                    if i != 0 {
                        put(out.write_str(", "))?;
                    }
                    put(write!(out, "{key}: "))?;
                    x.render(out, true)?;
                }
                put(out.write_char('}'))
            }
            Self::Range(span) => {
                let Some(end) = &span.end else {
                    return if span.exclude {
                        put(write!(
                            out,
                            "within (excluded {}, unbounded)",
                            &span.first - 1
                        ))
                    } else {
                        put(write!(out, "within (included {}, unbounded)", span.first))
                    };
                };
                let limit = if span.inclusive {
                    "included"
                } else {
                    "excluded"
                };
                put(write!(
                    out,
                    "within (included {}, {limit} {end})",
                    span.first
                ))
            }
            _ => Err(Invalid),
        }
    }
}

impl Sequence {
    pub(super) fn kind(&self) -> Elements {
        match self {
            Self::One(_, kind) | Self::Flat(_, kind) => *kind,
            Self::Words(_) | Self::Range { .. } => Elements::Plain,
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::One(..) => 1,
            Self::Flat(xs, _) => xs.len(),
            Self::Words(xs) => xs.len(),
            Self::Range { len, .. } => *len,
        }
    }

    fn get(&self, i: usize) -> Run<V> {
        match self {
            Self::One(x, _) if i == 0 => Ok(x.clone()),
            Self::Flat(xs, _) => xs.get(i).cloned().ok_or(Invalid),
            Self::Words(xs) => xs.get(i).copied().map(V::Small).ok_or(Invalid),
            Self::Range { first, len } if i < *len => {
                if let Ok(x) = i64::try_from(first)
                    && let Ok(i) = i64::try_from(i)
                    && let Some(y) = x.checked_add(i)
                {
                    Ok(V::Small(y))
                } else {
                    Ok(V::pack(Value::Num(first + i)))
                }
            }
            _ => Err(Invalid),
        }
    }

    fn materialize(&self, skip: usize) -> Run<(VecDeque<V>, Elements)> {
        let mut result = VecDeque::new();
        result.try_reserve(self.len() - skip).map_err(|_| Invalid)?;
        for i in skip..self.len() {
            result.push_back(self.get(i)?)
        }
        Ok((result, self.kind()))
    }
}

impl V {
    pub(in super::super) fn step(&self, i: usize) -> Run<Option<V>> {
        match self {
            Self::List(..) if i < self.len()? => self.at(i).map(Some),
            Self::List(..) => Ok(None),
            Self::Range(span) => {
                if let Ok(first) = i64::try_from(&span.first)
                    && let Ok(delta) = i64::try_from(i)
                    && let Some(x) = first.checked_add(delta)
                {
                    match &span.end {
                        None => return Ok(Some(V::Small(x))),
                        Some(end) if let Ok(end) = i64::try_from(end) => {
                            return Ok(
                                (x < end || span.inclusive && x == end).then_some(V::Small(x))
                            );
                        }
                        _ => (),
                    }
                }
                let x = &span.first + i;
                if let Some(end) = &span.end
                    && (x > *end || !span.inclusive && x == *end)
                {
                    return Ok(None);
                }
                Ok(Some(V::pack(Value::Num(x))))
            }
            _ => Err(Invalid),
        }
    }
}
