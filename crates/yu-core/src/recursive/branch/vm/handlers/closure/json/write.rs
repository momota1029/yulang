//! Iterate slices in order. The stack grows with nesting, not list length.
use super::*;

enum Task<'a> {
    Value(&'a Slot),
    More {
        object: bool,
        first: bool,
        items: &'a Closure,
        rest: std::ops::Range<usize>,
    },
}

fn bound(field: &Slot) -> Option<usize> {
    let Value::Num(n) = &field.atom()?.value else {
        return None;
    };
    usize::try_from(n).ok()
}

fn valid_number(s: &str) -> bool {
    matches!(s.as_bytes().first(), Some(b'-' | b'0'..=b'9'))
        && serde_json::from_str::<&RawValue>(s).is_ok_and(|value| value.get() == s)
}

fn quoted(out: &mut Vec<u8>, x: &Slot) -> Option<()> {
    serde_json::to_writer(out, string(x)?).ok()
}

impl JsonCall {
    pub(super) fn write(&self, input: &Slot) -> Option<Result<String, String>> {
        let mut out = Vec::new();
        let mut work = vec![Task::Value(input)];
        while let Some(task) = work.pop() {
            let input = match task {
                Task::Value(x) => x,
                Task::More {
                    object,
                    first,
                    items,
                    mut rest,
                } => {
                    let Some(at) = rest.next() else {
                        out.push(if object { b'}' } else { b']' });
                        continue;
                    };
                    let head = items.array_item(at)?;
                    if !first {
                        out.push(b',');
                    }
                    work.push(Task::More {
                        object,
                        first: false,
                        items,
                        rest,
                    });
                    if object {
                        let Slot::Closure(pair) = head else {
                            return None;
                        };
                        let [k, x] = &pair.fields[..] else {
                            return None;
                        };
                        if pair.tag != self.pair {
                            return None;
                        }
                        quoted(&mut out, k)?;
                        out.push(b':');
                        x
                    } else {
                        head
                    }
                }
            };
            let Slot::Closure(value) = input else {
                return None;
            };
            let tag = value.tag;
            match &value.fields[..] {
                [] if tag == self.null => out.extend_from_slice(b"null"),
                [x] if tag == self.boolean => {
                    let Value::Bit(b) = &x.atom()?.value else {
                        return None;
                    };
                    out.extend_from_slice(if *b { b"true" } else { b"false" });
                }
                [x] if tag == self.number => {
                    let raw = string(x)?;
                    if !valid_number(raw) {
                        return Some(Err("invalid JSON number".into()));
                    }
                    out.extend_from_slice(raw.as_bytes());
                }
                [x] if tag == self.string => quoted(&mut out, x)?,
                [Slot::Closure(items), lo, hi] if tag == self.array || tag == self.object => {
                    let object = tag == self.object;
                    let rest = bound(lo)?..bound(hi)?;
                    if rest.start > rest.end || rest.end > items.array_len() {
                        return None;
                    }
                    out.push(if object { b'{' } else { b'[' });
                    work.push(Task::More {
                        object,
                        first: true,
                        items,
                        rest,
                    });
                }
                _ => return None,
            }
        }
        Some(Ok(String::from_utf8(out).ok()?))
    }
}
