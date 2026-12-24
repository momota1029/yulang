//! Validate one complete text without converting its numbers or collecting
//! object keys in a map. The second pass only has to place validated tokens.
use super::*;

struct Frame {
    tag: usize,
    items: Vec<Slot>,
    key: Option<Slot>,
}

impl Frame {
    fn finish(self, pc: usize) -> Slot {
        let count = self.items.len();
        pack(
            self.tag,
            [
                pack(pc, self.items),
                Slot::scalar(Value::Num(0.into())),
                Slot::scalar(Value::Num(count.into())),
            ],
        )
    }
}

impl JsonCall {
    pub(super) fn read(&self, pc: usize, input: &str) -> Result<Slot, String> {
        let raw = serde_json::from_str::<&RawValue>(input).map_err(|e| e.to_string())?;
        let mut source = raw.get();
        let mut stack = Vec::new();
        while let Some(&b) = source.as_bytes().first() {
            let value = match b {
                b' ' | b'\t' | b'\r' | b'\n' | b':' | b',' => {
                    source = &source[1..];
                    continue;
                }
                b'[' | b'{' => {
                    stack.push(Frame {
                        tag: if b == b'[' { self.array } else { self.object },
                        items: Vec::new(),
                        key: None,
                    });
                    source = &source[1..];
                    continue;
                }
                b']' | b'}' => {
                    source = &source[1..];
                    stack
                        .pop()
                        .ok_or("unexpected closing delimiter")?
                        .finish(pc)
                }
                b'"' => {
                    let mut values =
                        serde_json::Deserializer::from_str(source).into_iter::<String>();
                    let value = values
                        .next()
                        .ok_or("missing JSON string")?
                        .map_err(|e| e.to_string())?;
                    source = &source[values.byte_offset()..];
                    if let Some(frame) = stack.last_mut()
                        && frame.tag == self.object
                        && frame.key.is_none()
                    {
                        frame.key = Some(text(value));
                        continue;
                    }
                    pack(self.string, [text(value)])
                }
                b'n' => {
                    source = &source[4..];
                    pack(self.null, [])
                }
                b'f' | b't' => {
                    let v = b == b't';
                    source = &source[if v { 4 } else { 5 }..];
                    pack(self.boolean, [Slot::scalar(Value::Bit(v))])
                }
                _ => {
                    let len = source
                        .bytes()
                        .take_while(|b| matches!(b, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9'))
                        .count();
                    if len == 0 {
                        return Err("expected a JSON value".into());
                    }
                    let (raw, rest) = source.split_at(len);
                    source = rest;
                    pack(self.number, [text(raw)])
                }
            };
            let Some(parent) = stack.last_mut() else {
                return Ok(value);
            };
            let item = if parent.tag == self.object {
                pack(
                    self.pair,
                    [parent.key.take().ok_or("missing object key")?, value],
                )
            } else {
                value
            };
            parent.items.push(item);
        }
        Err("expected a JSON value".into())
    }
}
