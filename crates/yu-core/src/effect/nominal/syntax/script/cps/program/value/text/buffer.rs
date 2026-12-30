//! An owned string can grow only after all other references to this
//! version have gone away. Boundary indexes see immutable Arc snapshots.
use super::*;
use std::cell::OnceCell;

#[derive(Default)]
pub(in super::super::super) struct Joined {
    pub(super) bytes: String,
    snapshot: OnceCell<Arc<str>>,
}

impl Joined {
    pub(in super::super) fn shared(&self) -> &Arc<str> {
        self.snapshot.get_or_init(|| Arc::from(self.bytes.as_str()))
    }
}

impl V {
    pub(in super::super::super) fn join_text(mut self, right: V, more: &[V]) -> Run<V> {
        let tail = right.text()?;
        let mut n = tail.len();
        for value in more {
            n = n.saturating_add(value.text()?.len());
        }
        let reserve = |s: &mut String, amount| {
            s.try_reserve(amount)
                .map_err(|_| RuntimeError::Abort("string too large".into()))
        };
        let append = |out: &mut Joined| -> Run<()> {
            out.snapshot.take();
            out.bytes.push_str(tail);
            for value in more {
                out.bytes.push_str(value.text()?);
            }
            Ok(())
        };
        if let Self::Joined(s) = &mut self
            && let Some(out) = Rc::get_mut(s)
        {
            reserve(&mut out.bytes, n)?;
            append(out)?;
            return Ok(self);
        }
        let head = self.text()?;
        let len = head.len().saturating_add(n);
        let mut short = arrayvec::ArrayString::new();
        if len <= short.capacity() {
            short.push_str(head);
            short.push_str(tail);
            for value in more {
                short.push_str(value.text()?);
            }
            return Ok(Self::ShortText(short));
        }
        let mut out = Joined::default();
        reserve(&mut out.bytes, len)?;
        out.bytes.push_str(head);
        append(&mut out)?;
        Ok(Self::Joined(Rc::new(out)))
    }
}

#[test]
fn joins_cross_the_small_text_limit_without_dropping_a_snapshot() {
    let v = V::capture("ab")
        .join_text(V::capture("cd"), &[V::capture("🦀")])
        .unwrap();
    assert!(matches!(v, V::ShortText(_)));
    let grown = v.join_text(V::capture("!"), &[]).unwrap();
    let copy = grown.clone();
    let result = grown.join_text(V::capture("?"), &[]).unwrap();
    assert_eq!(copy.text().unwrap(), "abcd🦀!");
    assert_eq!(result.text().unwrap(), "abcd🦀!?");
}
