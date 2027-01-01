//! Portable images can omit fields. The private print stream always
//! records each field, with a short form for scalar initializer bodies.
use super::*;

type Field<T> = Option<(Union, Option<Nominal>, T)>;
type Row<T> = [Field<T>; KINDS.len()];

// Only a single boolean entry without calls or a nominal result may
// use these tags. The low bits are its complete scalar return mask.
const MASK: u8 = 31;
const CODE: u8 = 0;
const READ: u8 = 32;
const NUMBER: u8 = 64;
const FULL: u8 = 255;
const _: () = assert!(Union::ALL.mask_index() == MASK as usize);

impl Image {
    pub(crate) fn save_print(&self, output: impl std::io::Write) -> Option<()> {
        use postcard::ser_flavors::{Flavor, io::WriteFlavor};

        // to_io flushes its writer after each value. Keep one serializer for
        // the image so tiny initializer bodies share the same deflate blocks.
        let mut writer = postcard::Serializer {
            output: WriteFlavor::new(output),
        };
        (self.initializers, &self.layouts, self.bodies.len())
            .serialize(&mut writer)
            .ok()?;
        for body in self.bodies.iter() {
            if body.entries.only_boolean()
                && let Some(entry) = &body.entries[Base::Bool as usize]
                && entry.nominal.is_none()
                && entry.calls.is_empty()
            {
                let bits = entry.returns.mask_index() as u8;
                match &body.code[..] {
                    [Instruction::Capture(i), Instruction::Return] => {
                        (READ | bits, *i).serialize(&mut writer).ok()?;
                    }
                    [
                        Instruction::Push(super::super::Value::Num(n)),
                        Instruction::Return,
                    ] if let Ok(x) = i64::try_from(n) => {
                        (NUMBER | bits, x).serialize(&mut writer).ok()?;
                    }
                    code => {
                        (CODE | bits, code).serialize(&mut writer).ok()?;
                    }
                }
                continue;
            }
            let row: Row<_> = std::array::from_fn(|i| {
                body.entries[i]
                    .as_ref()
                    .map(|e| (e.returns, e.nominal.clone(), e.calls.as_slice()))
            });
            (FULL, &body.code, row).serialize(&mut writer).ok()?;
        }
        writer.output.finalize().ok()?;
        Some(())
    }

    pub(crate) fn load_print(input: &[u8]) -> Option<Self> {
        let ((initializers, layouts, len), mut rest): ((usize, Layouts, usize), _) =
            postcard::take_from_bytes(input).ok()?;
        if initializers > len || len > rest.len() / 2 {
            return None;
        }
        let mut bodies = Vec::with_capacity(len.min(1 << 17));
        for _ in 0..len {
            let (&tag, source) = rest.split_first()?;
            let (body, tail) = if tag == FULL {
                let ((code, row), tail): ((Vec<Instruction>, Row<Vec<usize>>), _) =
                    postcard::take_from_bytes(source).ok()?;
                let entries = row
                    .map(|e| {
                        e.map(|(returns, nominal, calls)| Entry {
                            returns,
                            nominal,
                            calls,
                        })
                    })
                    .into();
                (Body { code, entries }, tail)
            } else {
                let entries = Entries::scalar(Union::from_mask_index((tag & MASK) as usize));
                let (code, tail) = match tag & !MASK {
                    READ => {
                        let (i, tail) = postcard::take_from_bytes(source).ok()?;
                        (vec![Instruction::Capture(i), Instruction::Return], tail)
                    }
                    NUMBER => {
                        let (x, tail) = postcard::take_from_bytes::<i64>(source).ok()?;
                        let v = super::super::Value::Num(x.into());
                        (vec![Instruction::Push(v), Instruction::Return], tail)
                    }
                    CODE => postcard::take_from_bytes(source).ok()?,
                    _ => return None,
                };
                (Body { code, entries }, tail)
            };
            bodies.push(body);
            rest = tail;
        }
        rest.is_empty().then(|| Self {
            initializers,
            layouts,
            bodies: bodies.into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::Value;

    #[test]
    fn initializer_count_does_not_multiply_stream_flushes() {
        #[derive(Default)]
        struct Sink(usize);
        impl std::io::Write for Sink {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                Ok(bytes.len())
            }

            fn flush(&mut self) -> std::io::Result<()> {
                self.0 += 1;
                Ok(())
            }
        }

        let bodies = (0_i64..1024)
            .map(|i| Body {
                code: vec![Instruction::Push(Value::Num(i.into())), Instruction::Return],
                entries: Entries::scalar(Union::ALL),
            })
            .collect::<Vec<_>>();
        let image = Image {
            initializers: bodies.len(),
            layouts: Layouts::new(),
            bodies: bodies.into(),
        };
        let mut sink = Sink::default();
        image.save_print(&mut sink).unwrap();
        assert_eq!(sink.0, 1);
    }

    #[test]
    fn all_scalar_tags_and_general_rows_keep_every_operand() {
        let mut bodies = Vec::new();
        for bits in 0..=MASK {
            let returns = Union::from_mask_index(bits as usize);
            for op in [
                Instruction::Capture(usize::MAX),
                Instruction::Push(Value::Num(i64::MIN.into())),
                Instruction::Push(Value::Num(i64::MAX.into())),
                Instruction::Push(Value::Num((i64::MAX as i128 + 1).into())),
                Instruction::Push(Value::Num((i64::MIN as i128 - 1).into())),
                Instruction::Load(0),
            ] {
                bodies.push(Body {
                    entries: Entries::scalar(returns),
                    code: vec![op, Instruction::Return],
                });
            }
        }
        let entry = Entry {
            returns: Union::NEVER,
            nominal: None,
            calls: vec![3, 5],
        };
        bodies.push(Body {
            entries: Entries::boolean(Some(entry.clone())),
            code: vec![Instruction::Capture(9), Instruction::Return],
        });
        let named = Entry {
            nominal: Some(Nominal {
                owner: 17,
                columns: vec![Union::ALL],
            }),
            calls: vec![],
            ..entry.clone()
        };
        bodies.push(Body {
            entries: Entries::boolean(Some(named.clone())),
            code: vec![Instruction::Return],
        });
        bodies.push(Body {
            entries: [Some(entry), None, Some(named), None, None].into(),
            code: vec![],
        });
        // These are codec inputs, not a linked program.
        let original = Image {
            initializers: 7,
            layouts: Layouts::new(),
            bodies: bodies.into(),
        };
        let mut bytes = vec![];
        original.save_print(&mut bytes).unwrap();
        let restored = Image::load_print(&bytes).unwrap();
        assert_eq!(original.initializers, restored.initializers);
        assert_eq!(original.bodies.len(), restored.bodies.len());
        for (old, new) in original.bodies.iter().zip(restored.bodies.iter()) {
            for i in 0..KINDS.len() {
                assert_eq!(old.entries[i], new.entries[i]);
            }
            assert_eq!(
                postcard::to_io(&old.code, vec![]).unwrap(),
                postcard::to_io(&new.code, vec![]).unwrap()
            );
        }
        assert!(Image::load_print(&bytes[..bytes.len() - 1]).is_none());
        bytes.push(0);
        assert!(Image::load_print(&bytes).is_none());
    }

    #[test]
    fn unassigned_tags_are_rejected() {
        let mut record = postcard::to_io(&(0_usize, Layouts::new(), 1_usize), vec![]).unwrap();
        let tag = record.len();
        record.extend([READ, 4]);
        assert!(Image::load_print(&record).is_some());
        for invalid in (NUMBER | MASK) + 1..FULL {
            record[tag] = invalid;
            assert!(Image::load_print(&record).is_none());
        }
    }
}
