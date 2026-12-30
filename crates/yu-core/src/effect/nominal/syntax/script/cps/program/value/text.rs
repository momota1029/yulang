//! Resolve bounds against the text in this activation. String offsets
//! count extended grapheme clusters. Iteration also accepts negative
//! endpoints, so validate the original endpoints only on an index.
use super::*;
use crate::recursive::branch::primitive;

mod buffer;
pub(in super::super) use buffer::Joined;

fn bad() -> RuntimeError {
    RuntimeError::Abort("string range out of bounds".into())
}

impl Interval {
    pub(super) fn endpoints(&self, s: &str) -> Run<(usize, usize)> {
        let start = usize::try_from(&self.first).map_err(|_| bad())?;
        if self.exclude && start == 0 {
            return Err(bad());
        }
        let stop = match &self.end {
            Some(n) => usize::try_from(n)
                .ok()
                .and_then(|i| i.checked_add(usize::from(self.inclusive)))
                .ok_or_else(bad)?,
            None => primitive::length(s),
        };
        Ok((start, stop))
    }

    fn bounds(&self, s: &str) -> Run<(usize, usize)> {
        let (start, stop) = self.endpoints(s)?;
        primitive::slice(s, start, stop).ok_or_else(bad)
    }
}

impl V {
    pub(in super::super) fn slice(
        &self,
        positions: &mut primitive::Positions,
        lo: i64,
        hi: i64,
    ) -> Run<Self> {
        self.cut(
            positions,
            usize::try_from(lo).map_err(|_| bad())?,
            usize::try_from(hi).map_err(|_| bad())?,
        )
    }

    pub(super) fn cut(
        &self,
        positions: &mut primitive::Positions,
        lo: usize,
        hi: usize,
    ) -> Run<Self> {
        let (start, stop) = match self {
            Self::Scalar(value) if let Value::Text(s) = value.as_ref() => {
                positions.slice(s, lo, hi)
            }
            Self::Joined(t) => positions.slice(t.shared(), lo, hi),
            _ => primitive::slice(self.text()?, lo, hi),
        }
        .ok_or_else(bad)?;
        Ok(Self::capture(&self.text()?[start..stop]))
    }

    pub(in super::super) fn path_data(&self) -> Run<&V> {
        fn field<'a>(value: &'a V, ty: &str, name: &str) -> Run<&'a V> {
            if let V::Struct(item, _) = value
                && item.layout.name.as_ref() == ty
                && let [key] = item.layout.keys.as_slice()
                && key.as_ref() == name
                && let [v] = item.fields.as_slice()
            {
                Ok(v)
            } else {
                Err(Invalid)
            }
        }
        use crate::effect::nominal::syntax::script::text::{BYTES, PATH};
        field(field(self, PATH, "raw")?, BYTES, "data")
    }
    pub(in super::super) fn native(op: primitive::Op, args: &[V]) -> Run<Self> {
        Self::native_in(op, args, None)
    }
    pub(in super::super) fn native_in(
        op: primitive::Op,
        args: &[V],
        state: Option<&mut primitive::TextState>,
    ) -> Run<Self> {
        use primitive::Op;
        let text = |s: &str| Self::pack(Value::Text(s.into()));
        let array = |xs| Self::list(xs, Elements::Plain);
        Ok(match (op, args) {
            (Op::Regex(pattern), [p, s]) if pattern.lists() => {
                let columns = pattern
                    .columns(p.text()?, s.text()?, state)
                    .ok_or(Invalid)?;
                Self::tuple(
                    columns
                        .into_iter()
                        .map(|xs| array(xs.into_iter().map(Self::pack).collect()))
                        .collect(),
                )
            }
            (Op::Length, [s]) => {
                Self::Small(i64::try_from(primitive::length(s.text()?)).map_err(|_| Invalid)?)
            }
            (Op::Trim | Op::TrimStart | Op::TrimEnd, [x]) => {
                let s = x.text()?;
                let t = primitive::trim(s, op);
                if t.len() == s.len() {
                    x.clone()
                } else {
                    text(t)
                }
            }
            (Op::SliceRange, [s, Self::Range(span)]) => {
                let s = s.text()?;
                let (i, j) = span.bounds(s)?;
                text(&s[i..j])
            }
            (Op::LineBlock, [pending, block]) => {
                use crate::recursive::branch::lists::TextBlock;
                let owned;
                let text = match block {
                    Self::Scalar(v) if let Value::Text(s) = v.as_ref() => s,
                    Self::Joined(t) => t.shared(),
                    Self::ShortText(s) => {
                        owned = Arc::from(s.as_str());
                        &owned
                    }
                    _ => return Err(Invalid),
                };
                let pending = match pending {
                    Self::List(0, data) if let Sequence::Block(parts) = &**data => parts.clone(),
                    xs if xs.len()? == 0 => TextBlock::default(),
                    xs => TextBlock::from_fragments(
                        (0..xs.len()?)
                            .map(|i| xs.at(i)?.scalar())
                            .collect::<Run<Vec<_>>>()?,
                    ),
                };
                let (rows, rest) = pending.advance(text).ok_or(Invalid)?;
                let view = |xs: TextBlock| {
                    if xs.len() == 0 {
                        Self::Empty
                    } else {
                        Self::List(0, Rc::new(Sequence::Block(xs)))
                    }
                };
                Self::tuple(vec![view(rows), view(rest)])
            }
            (Op::Lines, [x]) => {
                let s = x.text()?;
                let mut lines = s.split_inclusive('\n').map(text).collect::<VecDeque<_>>();
                if s.is_empty() || s.ends_with('\n') {
                    lines.push_back(text(""))
                }
                array(lines)
            }
            (Op::Rows, [source, sep]) => source.text_rows(sep.text()?)?,
            (Op::Project, [position, table]) => table.project_column(position)?,
            (Op::Cells, [line, sep]) => {
                let cells = primitive::cells(line.text()?, sep.text()?);
                array(cells.into_iter().map(Self::pack).collect())
            }
            (Op::Levels | Op::Numbers | Op::Required, [xs]) => {
                // Restrict the borrowed view to both ends of a list slice.
                if let Self::List(start, data) = xs
                    && let Sequence::Flat(items, _) = data.storage()
                {
                    Self::column(op, items.range(*start as usize..data.len()))?
                } else {
                    let (items, _) = xs.clone().into_flat()?;
                    Self::column(op, items.iter())?
                }
            }
            (Op::Split, [s, sep]) => {
                let values = primitive::parts(s.text()?, sep.text()?).map_or_else(
                    || VecDeque::from([s.clone()]),
                    |xs| xs.into_iter().map(Self::pack).collect(),
                );
                array(values)
            }
            (Op::Join, [xs, sep]) => {
                let sep = sep.text()?;
                let mut s = String::new();
                for i in 0..xs.len()? {
                    if i > 0 {
                        s.push_str(sep)
                    }
                    s.push_str(xs.at(i)?.text()?);
                }
                Self::pack(Value::Text(s.into()))
            }
            (Op::Encode, [s]) => {
                Self::packed(Base::Int, s.text()?.bytes().map(i64::from).collect(), None)
            }
            (Op::DecodeLossy, [xs]) => {
                let mut bytes = Vec::with_capacity(xs.len()?);
                for i in 0..xs.len()? {
                    let n = xs.at(i)?.integer()?;
                    bytes.push(
                        u8::try_from(&n)
                            .map_err(|_| RuntimeError::Abort("byte out of range".into()))?,
                    );
                }
                text(&String::from_utf8_lossy(&bytes))
            }
            _ => {
                let mut more = Components::new();
                let result = Self::scalar_result(op, args, state, |i, v| {
                    if i != more.len() + 1 {
                        return None;
                    }
                    more.push(v);
                    Some(())
                })?;
                if more.is_empty() {
                    result
                } else {
                    more.insert(0, result);
                    Self::components(more)
                }
            }
        })
    }

    fn column<'a>(op: primitive::Op, items: impl ExactSizeIterator<Item = &'a V>) -> Run<V> {
        use primitive::{Op, columns};
        let pair = match op {
            Op::Levels => {
                let (names, codes) = columns::encode(items, |v| v.text().ok()).ok_or(Invalid)?;
                [
                    Self::list(names.into(), Elements::Plain),
                    Self::packed(Base::Int, codes, None),
                ]
            }
            Op::Required => {
                let values = columns::required(items.map(|x| x.text().ok())).ok_or(Invalid)?;
                let words = values.into_iter().map(|n| n.to_bits() as i64).collect();
                return Ok(Self::packed(Base::Float, words, None));
            }
            Op::Numbers => {
                let (values, present) =
                    columns::parse_column(items.map(|x| x.text().ok())).ok_or(Invalid)?;
                let words = values.into_iter().map(|n| n.to_bits() as i64).collect();
                let bits = present.into_iter().map(i64::from).collect();
                [
                    Self::packed(Base::Float, words, None),
                    Self::packed(Base::Bool, bits, None),
                ]
            }
            _ => return Err(Invalid),
        };
        Ok(Self::tuple(pair.into()))
    }

    pub(in super::super) fn scalar_result(
        op: primitive::Op,
        args: &[V],
        state: Option<&mut primitive::TextState>,
        mut put: impl FnMut(usize, V) -> Option<()>,
    ) -> Run<V> {
        if let primitive::Op::Float(method) = op
            && let Some(answer) = method.run(|i| args.get(i)?.exact_real())
        {
            return Ok(V::Float(answer.to_bits()));
        }
        if let (primitive::Op::Decimal, [s]) = (op, args)
            && let Some((valid, n)) = primitive::decimal_word(s.text()?)
        {
            put(1, V::Small(n)).ok_or(Invalid)?;
            return Ok(V::Bit(valid));
        }
        // Borrow shared strings and large numbers. Only materialize
        // the immediate machine words for the scalar interface.
        let mut words = [None, None, None];
        for (k, x) in args.iter().enumerate() {
            if !matches!(x, Self::Scalar(_)) {
                *words.get_mut(k).ok_or(Invalid)? = Some(x.clone().scalar()?);
            }
        }
        let result = op
            .scalar(
                |k| match args.get(k)? {
                    Self::Scalar(x) => Some(x.as_ref()),
                    _ => words.get(k)?.as_ref(),
                },
                |i, v| put(i, Self::pack(v)),
                state,
            )
            .ok_or(Invalid)?
            .map_err(|s| RuntimeError::Abort(s.into()))?;
        Ok(Self::pack(result))
    }

    pub(in super::super) fn capture(s: &str) -> V {
        match arrayvec::ArrayString::from(s) {
            Ok(short) => Self::ShortText(short),
            Err(_) => Self::pack(Value::Text(s.into())),
        }
    }

    pub(in super::super) fn text(&self) -> Run<&str> {
        match self {
            Self::ShortText(s) => Ok(s),
            Self::Joined(t) => Ok(&t.bytes),
            Self::Scalar(v) if let Value::Text(s) = v.as_ref() => Ok(s),
            _ => Err(Invalid),
        }
    }

    pub(in super::super) fn splice(&self, span: &Interval, value: &V) -> Run<V> {
        let source = self.text()?;
        let (start, stop) = span.bounds(source)?;
        let item = value.text()?;
        let mut out = String::new();
        out.try_reserve_exact((source.len() - (stop - start)).saturating_add(item.len()))
            .map_err(|_| RuntimeError::Abort("string too large".into()))?;
        out.push_str(&source[..start]);
        out.push_str(item);
        out.push_str(&source[stop..]);
        Ok(V::pack(Value::Text(out.into())))
    }
}

#[test]
fn captures_fit_in_a_register_and_keep_complete_utf8() {
    assert!(std::mem::size_of::<V>() <= 16);
    for text in [
        "",
        "\r\n",
        "東京",
        "🔎🦀",
        "12345678",
        "123456789",
        "日本語",
    ] {
        let v = V::capture(text);
        assert_eq!(matches!(v, V::ShortText(_)), text.len() <= 8);
        assert_eq!(v.text().unwrap(), text);
        let Value::Text(copy) = v.scalar().unwrap() else {
            panic!("expected capture to remain text");
        };
        assert_eq!(&*copy, text);
    }
}
