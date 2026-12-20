//! LineWalk.advance / last_line. A fold keeps its position in Walks.
//! Escaping as a list is also legal, so borrowed random access can ask
//! for a shared materialization. Neither length nor walking needs it.
use super::{List, Node, OnceCell, Rc, Value};
use std::sync::Arc;

pub(super) struct Lines {
    text: Arc<str>,
    pub(super) len: usize,
    values: OnceCell<Rc<[Value]>>,
}

impl List {
    pub(in super::super) fn lines(text: Arc<str>) -> Self {
        Self(Some(Rc::new(Node::Lines(Lines {
            len: Self::line_count(&text),
            text,
            values: OnceCell::new(),
        }))))
    }

    pub(in super::super) fn line_count(text: &str) -> usize {
        1 + text.bytes().filter(|&b| b == b'\n').count()
    }
}

impl Lines {
    // A resumed continuation may revisit an earlier row. Recover its
    // byte position from the immutable source, without saving an index.
    pub(super) fn start(&self, row: usize) -> Option<usize> {
        if row == 0 {
            return Some(0);
        }
        self.text
            .match_indices('\n')
            .nth(row - 1)
            .map(|(i, _)| i + 1)
    }

    // A trailing LF leaves one more step at text.len(), even for CRLF.
    pub(super) fn step(&self, byte: usize) -> Option<(Value, Option<usize>)> {
        let tail = self.text.get(byte..)?;
        let next = tail.find('\n').map(|i| byte + i + 1);
        let line = &self.text[byte..next.unwrap_or(self.text.len())];
        Some((Value::Text(line.into()), next))
    }

    pub(super) fn values(&self) -> &Rc<[Value]> {
        self.values.get_or_init(|| {
            let empty = self.text.is_empty() || self.text.ends_with('\n');
            self.text
                .split_inclusive('\n')
                .chain(empty.then_some(""))
                .map(|line| Value::Text(line.into()))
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
