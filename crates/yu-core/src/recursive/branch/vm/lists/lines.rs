//! LineWalk.advance / last_line. A fold keeps its position in Walks.
//! Escaping as a list is also legal, so borrowed random access can ask
//! for a shared materialization. Neither length nor walking needs it.
use super::{List, Node, OnceCell, Rc, Value};
use std::sync::Arc;

// A read-only text list shared by the source interpreter and the VM.
// Only the immutable fragments cross this interface. In particular a
// partial line does not copy its prefix each time a block is received.
#[cfg(feature = "syntax")]
#[derive(Clone, Default)]
pub(crate) struct TextBlock(List);

#[cfg(feature = "syntax")]
impl TextBlock {
    pub(crate) fn from_fragments(parts: Vec<Value>) -> Self {
        Self(List::leaf(parts))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn get(&self, i: usize) -> Option<&Value> {
        self.0.slice().get(i)
    }

    // Only the completed rows from advance carry line boundaries.
    // A pending fragment list must stay intact until its next block.
    pub(crate) fn rows(&self) -> Option<impl Iterator<Item = &str>> {
        let Node::Lines(lines) = self.0.0.as_deref()? else {
            return None;
        };
        lines.complete_end?;
        Some(lines.borrowed())
    }

    pub(crate) fn advance(&self, text: &Arc<str>) -> Option<(Self, Self)> {
        let (rows, rest) = self.0.line_block(text)?;
        Some((Self(rows), Self(rest)))
    }
}

pub(super) struct Lines {
    text: Arc<str>,
    // A file block stops at its last LF. Its suffix is passed separately.
    complete_end: Option<usize>,
    // Only the first completed line can start in a preceding block.
    first: Option<Arc<str>>,
    pub(super) len: usize,
    values: OnceCell<Rc<[Value]>>,
}

impl List {
    pub(in super::super) fn lines(text: Arc<str>) -> Self {
        Self(Some(Rc::new(Node::Lines(Lines {
            len: Self::line_count(&text),
            complete_end: None,
            first: None,
            text,
            values: OnceCell::new(),
        }))))
    }

    // LineWalk.applyBlock. Keep the current block alive for its fold only.
    // With no LF, append a fragment without copying the previous fragments.
    pub(in super::super) fn line_block(&self, text: &Arc<str>) -> Option<(Self, Self)> {
        let Some(last) = text.rfind('\n') else {
            let rest = if text.is_empty() {
                self.clone()
            } else {
                self.append(&Self::one(Value::Text(text.clone())))?
            };
            return Some((Self::default(), rest));
        };
        let end = last + 1;
        let rest = if end == text.len() {
            Self::default()
        } else {
            Self::one(Value::Text(text[end..].into()))
        };
        let first = if self.len() == 0 {
            None
        } else {
            let mut joined = String::new();
            for part in self.slice() {
                let Value::Text(fragment) = part else {
                    return None;
                };
                joined.push_str(fragment);
            }
            joined.push_str(&text[..=text.find('\n')?]);
            Some(joined.into())
        };
        let rows = Lines {
            text: text.clone(),
            complete_end: Some(end),
            first,
            len: Self::line_count(text) - 1,
            values: OnceCell::new(),
        };
        Some((Self(Some(Rc::new(Node::Lines(rows)))), rest))
    }

    pub(in super::super) fn line_count(text: &str) -> usize {
        1 + text.bytes().filter(|&b| b == b'\n').count()
    }
}

impl Lines {
    // A resumed continuation may revisit an earlier row. Recover its
    // byte position from the immutable source, without saving an index.
    pub(super) fn start(&self, row: usize) -> Option<usize> {
        if row >= self.len {
            return None;
        }
        if row == 0 {
            return Some(0);
        }
        self.text
            .match_indices('\n')
            .nth(row - 1)
            .map(|(i, _)| i + 1)
    }

    // A trailing LF leaves one more step at text.len(), even for CRLF.
    fn row(&self, byte: usize) -> Option<(&str, Option<usize>)> {
        if self.complete_end.is_some_and(|end| byte >= end) {
            return None;
        }
        let tail = self.text.get(byte..)?;
        let next = tail.find('\n').map(|i| byte + i + 1);
        let line = &self.text[byte..next.unwrap_or(self.text.len())];
        let value = if byte == 0
            && let Some(head) = &self.first
        {
            head.as_ref()
        } else {
            line
        };
        Some((value, next.filter(|&end| Some(end) != self.complete_end)))
    }

    pub(super) fn borrowed(&self) -> impl Iterator<Item = &str> {
        let mut next = Some(0);
        std::iter::from_fn(move || {
            let (line, after) = self.row(next?)?;
            next = after;
            Some(line)
        })
    }

    pub(super) fn step(&self, byte: usize) -> Option<(Value, Option<usize>)> {
        let (line, next) = self.row(byte)?;
        let value = match (byte, &self.first) {
            (0, Some(first)) => first.clone(),
            _ => line.into(),
        };
        Some((Value::Text(value), next))
    }

    pub(super) fn values(&self) -> &Rc<[Value]> {
        self.values.get_or_init(|| {
            let mut next = Some(0);
            std::iter::from_fn(|| {
                let (v, after) = self.step(next?)?;
                next = after;
                Some(v)
            })
            .collect()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Instruction, Op, Slot, Walks};
    use super::*;
    use crate::fatal::Exit;
    use crate::recursive::branch::vm::choices::Choices;

    fn view(list: &List) -> &Lines {
        let Some(Node::Lines(lines)) = list.0.as_deref() else {
            panic!("line view expected")
        };
        lines
    }

    #[test]
    fn comparing_line_views_borrows_the_bytes_including_split_and_trailing_lines() {
        use super::super::Base;
        let whole = List::lines("a\r\nβ\n".into());
        let prior = List::one(Value::Text("a\r".into()));
        let (rows, _) = prior.line_block(&"\nβ\nrest".into()).unwrap();
        let joined = rows.append(&List::one(Value::Text("".into()))).unwrap();
        let flat = List::leaf(
            ["a\r\n", "β\n", ""]
                .into_iter()
                .map(|x| Value::Text(x.into()))
                .collect(),
        );
        assert_eq!(whole.equal(&joined, Base::Str), Some(true));
        assert_eq!(joined.equal(&flat, Base::Str), Some(true));
        assert_eq!(
            whole.equal(&List::lines("a\nβ\n".into()), Base::Str),
            Some(false)
        );
        assert!(view(&whole).values.get().is_none());
        assert!(view(&rows).values.get().is_none());
    }

    #[cfg(feature = "syntax")]
    #[test]
    fn borrowed_block_rows_include_the_joined_head_and_exclude_pending_bytes() {
        let (_, pending) = TextBlock::default().advance(&"α\r".into()).unwrap();
        assert!(pending.rows().is_none());
        let (rows, rest) = pending.advance(&"\n\nβ\rγ\ntail".into()).unwrap();
        for _ in 0..2 {
            assert!(rows.rows().unwrap().eq(["α\r\n", "\n", "β\rγ\n"]));
        }
        assert!(view(&rows.0).values.get().is_none());
        assert!(rest.rows().is_none());
        let (last, _) = rest.advance(&"\n".into()).unwrap();
        assert!(last.rows().unwrap().eq(["tail\n"]));
    }

    #[test]
    fn block_boundaries_preserve_every_line_and_repeated_seeks() {
        let text = "🍎\r\n\nx\ry\ne\u{301}\n終";
        for (i, _) in text.char_indices() {
            for (j, _) in text.char_indices().filter(|(j, _)| *j >= i) {
                let mut pending = List::default();
                let mut lines = Vec::new();
                let mut walks = Walks::default();
                for block in [&text[..i], &text[i..j], &text[j..]] {
                    let (rows, rest) = pending.line_block(&block.into()).unwrap();
                    pending = rest;
                    let walked: Vec<_> = (0..rows.len())
                        .map(|i| walks.at(1, &rows, i).unwrap())
                        .collect();
                    assert_eq!(walks.at(1, &rows, rows.len()), None);
                    if !walked.is_empty() {
                        assert!(view(&rows).values.get().is_none());
                        assert_eq!(walks.at(1, &rows, 0).as_ref(), walked.first());
                    }
                    assert_eq!(rows.slice(), walked);
                    lines.extend(walked);
                }
                let mut last = String::new();
                for part in pending.slice() {
                    let Value::Text(part) = part else { panic!() };
                    last.push_str(part);
                }
                lines.push(Value::Text(last.into()));
                assert_eq!(lines, List::lines(text.into()).slice());
            }
        }
    }

    #[test]
    fn walking_reads_only_the_requested_line_even_after_a_jump() {
        let text = "🍎\r\n\nx\ry\ne\u{301}\n";
        let xs = List::lines(text.into());
        let expected = ["🍎\r\n", "\n", "x\ry\n", "e\u{301}\n", ""];
        let op = Instruction {
            op: Op::Walk(0, 1),
            to: 2,
            cast: None,
        };
        let mut walks = Walks::default();
        let mut choices = Choices::default();
        assert_eq!(xs.len(), expected.len());
        for i in [0usize, 1, 2, 3, 4, 2, 3, 0, 4] {
            let mut cells = [
                Slot::List(xs.clone()),
                Slot::scalar(Value::Num(i.into())),
                Slot::scalar(Value::Num(0.into())),
            ];
            assert!(!op.read_flat(&mut cells, &mut choices));
            let Some(Exit::Return(result)) = op.execute(&cells, &mut walks, None) else {
                panic!("walk failed")
            };
            assert_eq!(
                result.atom().unwrap().value,
                Value::Text(expected[i].into())
            );
            assert!(view(&xs).values.get().is_none());
        }
        let items: Vec<_> = expected
            .into_iter()
            .map(|s| Value::Text(s.into()))
            .collect();
        assert_eq!(xs.trim(1, 1).unwrap().slice(), &items[1..4]);
        assert_eq!(xs.slice(), items);
    }

    #[test]
    fn a_new_root_and_pending_right_branches_reset_the_byte_position() {
        let xs = List::lines("ab\ncd\n".into());
        let ys = List::lines("你好\nx".into());
        let empty = List::lines("".into());
        let joined = xs.append(&empty).unwrap().append(&ys).unwrap();
        let mut walks = Walks::default();
        assert_eq!(walks.at(1, &xs, 0), Some(Value::Text("ab\n".into())));
        assert_eq!(walks.at(1, &ys, 1), Some(Value::Text("x".into())));
        for (i, value) in ["ab\n", "cd\n", "", "", "你好\n", "x"].iter().enumerate() {
            assert_eq!(walks.at(1, &joined, i), Some(Value::Text((*value).into())));
        }
        assert_eq!(walks.at(1, &joined, 6), None);
        for list in [&xs, &ys, &empty] {
            assert!(view(list).values.get().is_none());
        }
    }
}
