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

    pub(in super::super) fn is_list(&self) -> bool {
        matches!(self, Self::Empty | Self::ShotList(_) | Self::List(..))
    }

    pub(in super::super) fn sequence(self) -> Run<V> {
        match self {
            _ if self.is_list() => Ok(self),
            Self::Struct(data, _) => {
                let fields = data.layout.traversal.as_ref().ok_or(Invalid)?;
                Ok(Self::flat(
                    fields.iter().map(|&i| data.fields[i].clone()).collect(),
                ))
            }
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
            Self::Struct(data, _) => Ok(data.fields.len()),
            Self::Tuple(xs, _) => Ok(xs.len()),
            Self::Empty => Ok(0),
            Self::ShotList(_) => Ok(1),
            Self::List(skip, data) => Ok(data.len() - *skip as usize),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn at(&self, pos: usize) -> Run<V> {
        match self {
            Self::Struct(data, _) => data.fields.get(pos).cloned().ok_or(Invalid),
            Self::Tuple(xs, _) => xs.get(pos).cloned().ok_or(Invalid),
            Self::ShotList(k) if pos == 0 => Ok(Self::Resume(k.clone())),
            Self::List(skip, data) => data.get((*skip as usize).checked_add(pos).ok_or(Invalid)?),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn index(
        &self,
        value: &V,
        positions: &mut crate::recursive::branch::primitive::Positions,
    ) -> Run<V> {
        if let Self::Range(span) = value {
            let (start, end) = span.endpoints(self.text()?)?;
            return self.cut(positions, start, end);
        }
        self.at(self.checked_index(value)?)
    }

    pub(in super::super) fn checked_index(&self, value: &V) -> Run<usize> {
        if let V::Small(pos) = *value
            && let Ok(i) = usize::try_from(pos)
            && i < self.len()?
        {
            return Ok(i);
        }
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

    pub(in super::super) fn named_field(&self, name: &str) -> Run<&V> {
        match self {
            Self::Struct(data, _) => Ok(&data.fields[data.layout.field(name)?]),
            Self::Record(r, _) => r.get(name).ok_or(Invalid),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn project(&self, key: &Projection) -> Run<V> {
        match (key, self) {
            (Projection::IsRecord, x) => Ok(Self::Bit(matches!(x, Self::Record(..)))),
            (Projection::Length, x) => {
                Ok(Self::Small(i64::try_from(x.len()?).map_err(|_| Invalid)?))
            }
            (Projection::Item(i), x) => x.at(*i),
            (Projection::FromEnd(n), x) => x.at(x.len()?.checked_sub(*n).ok_or(Invalid)?),
            (Projection::Rest(0, 0), x) if x.is_list() => Ok(x.clone()),
            // In particular [k, ..rest] must not retain a hidden
            // reference to k inside a logically empty rest.
            (Projection::Rest(start, end), x)
                if x.is_list() && start.checked_add(*end) == Some(x.len()?) =>
            {
                Ok(Self::Empty)
            }
            (Projection::Rest(start, end), Self::List(skip, xs)) => {
                let start = (*skip as usize).checked_add(*start).ok_or(Invalid)?;
                let end = xs.len().checked_sub(*end).ok_or(Invalid)?;
                if end < start {
                    return Err(Invalid);
                }
                if let Ok(offset) = u32::try_from(start) {
                    if end == xs.len() {
                        return Ok(Self::List(offset, xs.clone()));
                    }
                    // RegisterCalls.view. Keep at most one bound, even
                    // after repeated matches on [..init, last]. For a
                    // continuation or closure, keep dropping the excluded
                    // elements and recomputing the visible permissions.
                    if xs.can_bound(*skip as usize, start, end) {
                        let source = match &**xs {
                            Sequence::Prefix { source, .. } => source,
                            _ => xs,
                        };
                        let view = Sequence::Prefix {
                            source: source.clone(),
                            end,
                        };
                        return Ok(Self::List(offset, Rc::new(view)));
                    }
                }
                let items = (start..end).map(|i| xs.get(i)).collect::<Run<_>>()?;
                Ok(Self::flat(items))
            }
            // A derived Eq method sees a constructor's private columns.
            (Projection::Named(name), Self::Node(_) | Self::WideNode(_)) => {
                let (tag, fields) = self.node_parts().ok_or(Invalid)?;
                let columns = &tag.comparison.as_ref().ok_or(Invalid)?.fields;
                let index = columns.iter().position(|k| k == name).ok_or(Invalid)?;
                if columns.len() == 1 {
                    self.variant_payload().ok_or(Invalid)
                } else {
                    fields.get(index).cloned().ok_or(Invalid)
                }
            }
            (Projection::Named(name), Self::Variant(tag, _)) => {
                let value = tag.1.as_ref().ok_or(Invalid)?;
                if !tag.0.named.is_empty() {
                    return value.project(key);
                }
                let columns = &tag.0.comparison.as_ref().ok_or(Invalid)?.fields;
                let index = columns.iter().position(|k| k == name).ok_or(Invalid)?;
                if columns.len() == 1 {
                    Ok(value.clone())
                } else {
                    value.at(index)
                }
            }
            (Projection::Named(name), _) => self.named_field(name).cloned(),
            (Projection::Has(name), Self::Struct(data, _)) => {
                Ok(Self::Bit(data.layout.field(name).is_ok()))
            }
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
        if let Self::Resume(k) = item {
            return Self::ShotList(k);
        }
        let kind = Elements::of(&item);
        Self::List(0, Rc::new(Sequence::One(item, kind)))
    }

    pub(in super::super) fn list(items: VecDeque<V>, kind: Elements) -> Self {
        Self::List(0, Rc::new(Sequence::Flat(items, kind)))
    }

    // Only Push and its numerical prefix use this slot as a builder.
    // The empty value may be copied into arbitrarily many resumptions.
    pub(in super::super) fn push_buffer(&mut self) -> Option<(&mut VecDeque<V>, &mut Elements)> {
        if matches!(self, Self::Empty) {
            *self = Self::list(VecDeque::new(), Elements::Plain);
        }
        let Self::List(0, owner) = self else {
            return None;
        };
        let Sequence::Flat(items, kind) = Rc::make_mut(owner) else {
            return None;
        };
        Some((items, kind))
    }

    // Recover unique storage on a dead intermediate. A retained version
    // (e.g. on a second resumption) continues to point at the old deque.
    pub(in super::super) fn into_flat(self) -> Run<(VecDeque<V>, Elements)> {
        let (skip, items) = match self {
            Self::Empty => return Ok((VecDeque::new(), Elements::Plain)),
            Self::ShotList(k) => {
                let kind = Elements::Shots(k.source);
                return Ok((VecDeque::from([Self::Resume(k)]), kind));
            }
            Self::List(skip, items) => (skip, items),
            _ => return Err(Invalid),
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

    pub(in super::super) fn append(mut self, mut right: V) -> Run<V> {
        let left_len = self.len()?;
        if left_len == 0 {
            return Ok(right);
        }
        let right_len = right.len()?;
        if right_len == 0 {
            return Ok(self);
        }
        // A reverse fold grows the right operand. Only its last owner
        // can discard a matched prefix and prepend in the same deque.
        if left_len < right_len
            && let Self::List(skip, xs) = &mut right
            && let Some(Sequence::Flat(items, kind)) = Rc::get_mut(xs)
        {
            let left_kind = match &self {
                Self::List(_, xs) => xs.kind(),
                Self::ShotList(k) => Elements::Shots(k.source),
                _ => return Err(Invalid),
            };
            items.drain(..*skip as usize);
            *skip = 0;
            items.try_reserve(left_len).map_err(|_| Invalid)?;
            if left_len == 1 && left_kind == Elements::Plain {
                let v = self.at(0)?;
                kind.add(&v, false);
                items.push_front(v);
            } else {
                *kind = left_kind.join(*kind);
                for i in (0..left_len).rev() {
                    items.push_front(self.at(i)?);
                }
            }
            return Ok(right);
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

    // Packed numbers, ranges and text cannot dispatch to a member,
    // even in a program that compares nominal elements elsewhere.
    pub(in super::super) fn may_call_element(&self) -> bool {
        matches!(self, Self::List(_, seq) if matches!(seq.storage(),
            Sequence::Rows(_)
            | Sequence::One(_, Elements::Plain | Elements::Mixed)
            | Sequence::Flat(_, Elements::Plain | Elements::Mixed)))
    }

    fn equal_positions(&self, other: &Self, same: impl Fn(&V, &V) -> Run<bool>) -> Run<bool> {
        let n = self.len()?;
        if n != other.len()? {
            return Ok(false);
        }
        for i in 0..n {
            if !same(&self.at(i)?, &other.at(i)?)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Only standard list/opt paths can carry a numeric comparison
    // floor. Apply it to the pair, never to the whole list in advance.
    pub(super) fn equal_reals(&self, other: &Self) -> Run<bool> {
        match (self, other) {
            (a, b) if let (Some(x), Some(y)) = (a.variant_tag(), b.variant_tag()) => {
                if !Arc::ptr_eq(x, y) {
                    return Ok(false);
                }
                match (a.variant_payload(), b.variant_payload()) {
                    (Some(x), Some(y)) => x.equal_reals(&y),
                    (None, None) => Ok(true),
                    _ => Err(Invalid),
                }
            }
            (x, y) if x.is_list() && y.is_list() => x.equal_positions(y, Self::equal_reals),
            (x, y) => {
                let first = x.clone().widen(Some(&Shape::Number(Base::Float)))?;
                binary(Arithmetic::Eq, first, y.clone())?.bit()
            }
        }
    }

    pub(super) fn equal(&self, other: &Self) -> Run<bool> {
        let same = |x: &V, y: &V| binary(Arithmetic::Eq, x.clone(), y.clone())?.bit();
        match (self, other) {
            (Self::Struct(a, _), Self::Struct(b, _)) => {
                if !Arc::ptr_eq(&a.layout, &b.layout) {
                    return Ok(false);
                }
                for &i in a.layout.equality.as_ref().ok_or(Invalid)? {
                    if !same(&a.fields[i], &b.fields[i])? {
                        return Ok(false);
                    }
                }
            }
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
            _ => return self.equal_positions(other, same),
        }
        Ok(true)
    }
}

impl Sequence {
    // Excluding a nested value must release its owner. Otherwise a fold
    // discarding a field containing its previous result could retain a
    // chain of invisible lists and recurse arbitrarily deeply on drop.
    // Check just the newly hidden cells. Materialize short remnants
    // instead of keeping a disproportionately large deque alive.
    fn can_bound(&self, skip: usize, start: usize, end: usize) -> bool {
        if !self.kind().plain() {
            return false;
        }
        let Self::Flat(items, _) = self.storage() else {
            return true;
        };
        end - start >= items.len() / 4
            && items
                .range(skip..start)
                .chain(items.range(end..self.len()))
                .all(|v| matches!(v, V::Unit) || v.is_scalar())
    }

    // Callers borrowing storage must restrict it to the visible length.
    pub(in super::super) fn storage(&self) -> &Self {
        match self {
            Self::Prefix { source, .. } => source,
            _ => self,
        }
    }

    pub(super) fn kind(&self) -> Elements {
        match self {
            Self::One(_, kind) | Self::Flat(_, kind) => *kind,
            Self::Prefix { source, .. } => source.kind(),
            Self::Packed(xs) => xs.kind(),
            Self::Block(_) | Self::Rows(_) | Self::Range { .. } => Elements::Plain,
        }
    }

    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::One(..) => 1,
            Self::Prefix { end, .. } => *end,
            Self::Flat(xs, _) => xs.len(),
            Self::Block(xs) => xs.len(),
            Self::Rows(xs) => xs.len(),
            Self::Packed(xs) => xs.len(),
            Self::Range { len, .. } => *len,
        }
    }

    fn get(&self, i: usize) -> Run<V> {
        match self {
            Self::One(x, _) if i == 0 => Ok(x.clone()),
            Self::Prefix { source, end } if i < *end => source.get(i),
            Self::Flat(xs, _) => xs.get(i).cloned().ok_or(Invalid),
            Self::Block(xs) => xs.get(i).ok_or(Invalid),
            Self::Packed(xs) => xs.get(i),
            Self::Rows(xs) => xs.row(i),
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
            Self::Struct(data, _) => {
                let fields = data.layout.traversal.as_ref().ok_or(Invalid)?;
                Ok(fields.get(i).map(|&j| data.fields[j].clone()))
            }
            _ if self.is_list() => (i < self.len()?).then(|| self.at(i)).transpose(),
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

#[cfg(test)]
mod tests;
