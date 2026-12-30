//! Immutable text lists. File blocks keep their own LF and fragment
//! semantics. Split stores the ends of fields selected by FieldBoundary,
//! including empty fields. A fold or join can borrow them directly.
use super::*;
use crate::recursive::branch::{lists::TextBlock, primitive};
use std::cell::OnceCell;

#[derive(Clone)]
pub(in super::super) enum Block {
    Lines(TextBlock),
    Split(Rc<Fields>),
}

pub(in super::super) struct Fields {
    source: Arc<str>,
    separator: usize,
    fields: Vec<Field>,
}

struct Field {
    end: usize,
    // Keep random access cheap without allocating a string per field.
    value: OnceCell<Rc<Value>>,
}

impl Field {
    fn new(end: usize) -> Self {
        Self {
            end,
            value: OnceCell::new(),
        }
    }
}

impl Fields {
    fn field(&self, i: usize) -> &str {
        let start = if i == 0 {
            0
        } else {
            self.fields[i - 1].end + self.separator
        };
        &self.source[start..self.fields[i].end]
    }

    pub(in super::super) fn rows(&self) -> impl Iterator<Item = &str> {
        (0..self.fields.len()).map(|i| self.field(i))
    }
}

impl Block {
    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::Lines(xs) => xs.len(),
            Self::Split(xs) => xs.fields.len(),
        }
    }

    pub(super) fn get(&self, i: usize) -> Option<V> {
        match self {
            Self::Lines(xs) => xs.get(i).cloned().map(V::pack),
            Self::Split(xs) => {
                let field = xs.fields.get(i)?;
                let text = xs.field(i);
                if let Ok(s) = arrayvec::ArrayString::from(text) {
                    return Some(V::ShortText(s));
                }
                let value = field
                    .value
                    .get_or_init(|| Rc::new(Value::Text(text.into())));
                Some(V::Scalar(value.clone()))
            }
        }
    }
}

impl V {
    pub(super) fn split_text(&self, sep: &str) -> Run<Self> {
        let mut fields = Vec::new();
        let mut start = 0;
        if !primitive::split_with(self.text()?, sep, |field| {
            let end = start + field.len();
            fields.push(Field::new(end));
            start = end + sep.len();
        }) {
            return Ok(Self::single(self.clone()));
        }
        self.text_fields(sep.len(), fields)
    }

    pub(super) fn line_fields(&self) -> Run<Self> {
        // LineWalk counts LF even in CRLF. The terminator belongs to
        // the row, and the last row exists even when it is empty.
        let text = self.text()?;
        let mut fields: Vec<_> = text
            .match_indices('\n')
            .map(|(at, _)| Field::new(at + 1))
            .collect();
        if fields.is_empty() {
            return Ok(Self::single(self.clone()));
        }
        fields.push(Field::new(text.len()));
        self.text_fields(0, fields)
    }

    fn text_fields(&self, separator: usize, fields: Vec<Field>) -> Run<Self> {
        let Value::Text(source) = self.clone().scalar()? else {
            return Err(Invalid);
        };
        let block = Block::Split(Rc::new(Fields {
            source,
            separator,
            fields,
        }));
        Ok(Self::List(0, Rc::new(Sequence::Block(block))))
    }

    // Mapped strings share the same view as split fields. Retain the
    // exact byte ends, even if the concatenated string happens to join
    // graphemes across two separate elements.
    pub(in super::super) fn generate_fields(
        len: usize,
        mut emit: impl FnMut(usize, &mut String) -> Option<()>,
    ) -> Option<Self> {
        let mut joined = String::new();
        let mut fields = Vec::new();
        fields.try_reserve_exact(len).ok()?;
        for i in 0..len {
            emit(i, &mut joined)?;
            fields.push(Field::new(joined.len()));
        }
        let block = Block::Split(Rc::new(Fields {
            source: joined.into(),
            separator: 0,
            fields,
        }));
        Some(Self::List(0, Rc::new(Sequence::Block(block))))
    }

    pub(super) fn join_parts(&self, sep: &str) -> Run<Self> {
        let mut out = String::new();
        let mut add = |i, text: &str| {
            if i != 0 {
                out.push_str(sep);
            }
            out.push_str(text);
        };
        // Both bounds belong to the view, even for a flat source.
        match self {
            Self::List(skip, data) if let Sequence::Flat(xs, _) = data.storage() => {
                for (i, x) in xs.range(*skip as usize..data.len()).enumerate() {
                    add(i, x.text()?);
                }
            }
            Self::List(skip, data) if let Sequence::Block(Block::Split(xs)) = data.storage() => {
                for (i, index) in (*skip as usize..data.len()).enumerate() {
                    add(i, xs.field(index));
                }
            }
            _ => {
                for i in 0..self.len()? {
                    add(i, self.at(i)?.text()?);
                }
            }
        }
        Ok(Self::pack(Value::Text(out.into())))
    }
}

#[test]
fn split_and_join_use_whole_graphemes_and_the_visible_list_bounds() {
    for (source, sep, expected) in [
        ("a\r\nb\nc", "\n", &["a\r\nb", "c"][..]),
        ("e\u{301}ée", "e", &["e\u{301}é", ""]),
        ("aaa", "aa", &["", "a"]),
        ("あ", "", &["あ"]),
        ("", ",", &[""]),
        (
            "::123456789::::猫::",
            "::",
            &["", "123456789", "", "猫", ""],
        ),
    ] {
        let xs = V::capture(source).split_text(sep).unwrap();
        assert_eq!(xs.len().unwrap(), expected.len());
        assert_eq!(xs.join_parts(sep).unwrap().text().unwrap(), source);
        for (i, field) in expected.iter().enumerate() {
            assert_eq!(xs.at(i).unwrap().text().unwrap(), *field);
        }
        if expected.len() > 2 {
            let flat = V::flat(expected.iter().map(|x| V::capture(x)).collect());
            for list in [xs, flat] {
                let view = list.project(&Projection::Rest(1, 1)).unwrap();
                assert_eq!(
                    view.join_parts("|").unwrap().text().unwrap(),
                    "123456789||猫"
                );
            }
        }
    }
}

#[test]
fn line_views_keep_lf_and_the_last_row_while_file_blocks_defer_it() {
    use primitive::Op;
    let check = |items: &V, expected: &[&str]| {
        assert_eq!(items.len().unwrap(), expected.len());
        for (i, field) in expected.iter().enumerate() {
            assert_eq!(items.at(i).unwrap().text().unwrap(), *field);
        }
    };
    for (source, lines, split) in [
        ("", &[""][..], &[""][..]),
        ("x", &["x"], &["x"]),
        ("\n\n", &["\n", "\n", ""], &["", "", ""]),
        ("a\r\nb\n", &["a\r\n", "b\n", ""], &["a\r\nb", ""]),
        (
            "🍎\r\ne\u{301}",
            &["🍎\r\n", "e\u{301}"],
            &["🍎\r\ne\u{301}"],
        ),
    ] {
        let items = V::native(Op::Lines, &[V::capture(source)]).unwrap();
        check(&items, lines);
        assert_eq!(items.join_parts("").unwrap().text().unwrap(), source);
        check(&V::capture(source).split_text("\n").unwrap(), split);
        let block = V::native(Op::LineBlock, &[V::Empty, V::capture(source)]).unwrap();
        check(&block.at(0).unwrap(), &lines[..lines.len() - 1]);
        let last = *lines.last().unwrap();
        if last.is_empty() {
            check(&block.at(1).unwrap(), &[]);
        } else {
            check(&block.at(1).unwrap(), &[last]);
        }
    }
    let start = V::native(Op::LineBlock, &[V::Empty, V::capture("abc\r")]).unwrap();
    let end = V::native(Op::LineBlock, &[start.at(1).unwrap(), V::capture("\n\n")]).unwrap();
    check(&end.at(0).unwrap(), &["abc\r\n", "\n"]);
    check(&end.at(1).unwrap(), &[]);
}

#[test]
fn generated_text_fields_keep_individual_unicode_boundaries() {
    let values = ["x", "\u{301}", "", "\r", "\n", "123456789", "終"];
    let xs = V::generate_fields(values.len(), |i, out| {
        out.push_str(values[i]);
        Some(())
    })
    .unwrap();
    for (i, value) in values.iter().enumerate() {
        assert_eq!(xs.at(i).unwrap().text().unwrap(), *value);
    }
    assert_eq!(
        xs.join_parts("|").unwrap().text().unwrap(),
        values.join("|")
    );
}
