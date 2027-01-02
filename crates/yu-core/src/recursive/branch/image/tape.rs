//! Portable images can omit fields. The private print stream always
//! records each field, with a short form for scalar initializer bodies.
use super::super::{Op, Value, short::Short};
use super::*;

type Field<T> = Option<(Union, Option<Nominal>, T)>;
type Row<T> = [Field<T>; KINDS.len()];

// Only a single boolean entry without calls or a nominal result may
// use these tags. The low bits are its complete scalar return mask.
const MASK: u8 = 31;
const CODE: u8 = 0;
const READ: u8 = 32;
const NUMBER: u8 = 64;
const ATOM: u8 = 96;
const BINARY: u8 = 128;
const SELECT: u8 = 160;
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
        for (index, body) in self.bodies.iter().enumerate() {
            if body.entries.only_boolean()
                && let Some(entry) = &body.entries[Base::Bool as usize]
                && entry.nominal.is_none()
                && entry.calls.is_empty()
            {
                let bits = entry.returns.mask_index() as u8;
                let base = index.saturating_sub(self.public());
                match Short::read(body.code, |i, _| Operand::save(i, base)) {
                    Some(Short::Atom(Operand::Read(n))) => (READ | bits, n).serialize(&mut writer),
                    Some(Short::Atom(Operand::Number(n))) => {
                        (NUMBER | bits, n).serialize(&mut writer)
                    }
                    Some(Short::Atom(x)) => (ATOM | bits, x).serialize(&mut writer),
                    Some(Short::Binary(a, op, b)) => {
                        (BINARY | bits, a, op, b).serialize(&mut writer)
                    }
                    Some(Short::Select(test, yes, no)) => {
                        (SELECT | bits, test, yes, no).serialize(&mut writer)
                    }
                    None => (CODE | bits, body.code).serialize(&mut writer),
                }
                .ok()?;
                continue;
            }
            let row: Row<_> = std::array::from_fn(|i| {
                body.entries[i]
                    .as_ref()
                    .map(|e| (e.returns, e.nominal.clone(), e.calls.as_slice()))
            });
            (FULL, body.code, row).serialize(&mut writer).ok()?;
        }
        writer.output.finalize().ok()?;
        Some(())
    }

    // Keep the body loop separate from deserializing the surrounding
    // script. Otherwise LLVM can inline the entire loop into the caller
    // and leave a call for every short operand inside it.
    #[inline(never)]
    pub(crate) fn load_print(input: &[u8], events: usize) -> Option<Self> {
        let ((initializers, layouts, len), mut rest): ((usize, Layouts, usize), _) =
            postcard::take_from_bytes(input).ok()?;
        if initializers != events || initializers > len || len > rest.len() / 2 {
            return None;
        }
        let mut bodies = Packed::new(len, rest.len(), events);
        for index in 0..len {
            let (&tag, source) = rest.split_first()?;
            let base = index.saturating_sub(len - initializers);
            let mut entry = u32::from(tag & MASK);
            // Push straight into the buffer. Extending from an array
            // can copy the entire temporary through an owning iterator.
            rest = match tag & !MASK {
                READ => {
                    let (n, tail) = postcard::take_from_bytes(source).ok()?;
                    bodies.code.push(Operand::Read(n).load(base));
                    bodies.code.push(Instruction::Return);
                    tail
                }
                NUMBER => {
                    let (n, tail) = postcard::take_from_bytes(source).ok()?;
                    bodies.code.push(Operand::Number(n).load(base));
                    bodies.code.push(Instruction::Return);
                    tail
                }
                ATOM => {
                    let (x, tail) = postcard::take_from_bytes::<Operand>(source).ok()?;
                    bodies.code.push(x.load(base));
                    bodies.code.push(Instruction::Return);
                    tail
                }
                BINARY => {
                    let ((a, op, b), tail) =
                        postcard::take_from_bytes::<(Operand, Op, Operand)>(source).ok()?;
                    bodies.code.push(a.load(base));
                    bodies.code.push(b.load(base));
                    bodies.code.push(Instruction::Op(op));
                    bodies.code.push(Instruction::Return);
                    tail
                }
                SELECT => {
                    let ((test, yes, no), tail) =
                        postcard::take_from_bytes::<(Operand, Operand, Operand)>(source).ok()?;
                    bodies.code.push(test.load(base));
                    bodies.code.push(Instruction::JumpUnless(4));
                    bodies.code.push(yes.load(base));
                    bodies.code.push(Instruction::Jump(5));
                    bodies.code.push(no.load(base));
                    bodies.code.push(Instruction::Return);
                    tail
                }
                CODE => append_code(source, &mut bodies.code)?,
                _ if tag == FULL => {
                    let source = append_code(source, &mut bodies.code)?;
                    let (row, tail) = postcard::take_from_bytes::<Row<Vec<usize>>>(source).ok()?;
                    entry = u32::try_from(bodies.entries.len()).ok()?;
                    bodies.entries.push(
                        row.map(|e| {
                            e.map(|(returns, nominal, calls)| Entry {
                                returns,
                                nominal,
                                calls,
                            })
                        })
                        .into(),
                    );
                    tail
                }
                _ => return None,
            };
            let end = u32::try_from(bodies.code.len()).ok()?;
            bodies.rows.push(Boundary { end, entry });
        }
        rest.is_empty().then(|| Self {
            initializers,
            layouts,
            bodies: BodyTable::Packed(Box::new(bodies)),
        })
    }
}

// Both offsets come from the decoded buffer, never from the input.
// The leading boundary makes empty bodies and the first body ordinary
// adjacent pairs. Jump targets remain relative to the start of each body.
struct Boundary {
    end: u32,
    entry: u32,
}

pub(in super::super) struct Packed {
    code: Vec<Instruction>,
    rows: Vec<Boundary>,
    entries: Vec<Entries>,
}

impl Packed {
    fn new(len: usize, bytes: usize, events: usize) -> Self {
        // A binary expression occupies four instructions. Reserve at most
        // one per encoded byte and cap speculation even for corrupt counts.
        // The event column is already decoded. For large programs allow
        // another block only when that many actual rows were observed.
        let cap = if events > 1 << 17 { 1 << 18 } else { 1 << 17 };
        let count = len.min(cap);
        let mut rows = Vec::with_capacity(count + 1);
        rows.push(Boundary { end: 0, entry: 0 });
        Self {
            code: Vec::with_capacity((4 * count).min(bytes)),
            rows,
            // The low five bits index the same scalar masks as the wire
            // format. General entries follow them, in encounter order.
            entries: (0..=MASK)
                .map(|bits| Entries::scalar(Union::from_mask_index(bits as usize)))
                .collect(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.rows.len() - 1
    }

    #[inline]
    fn row(&self, i: usize) -> Option<(std::ops::Range<usize>, usize)> {
        let [previous, current] = self.rows.get(i..)?.first_chunk::<2>()?;
        Some((
            previous.end as usize..current.end as usize,
            current.entry as usize,
        ))
    }

    #[inline]
    pub(super) fn get(&self, i: usize) -> Option<BodyRef<'_>> {
        let (range, entry) = self.row(i)?;
        Some(Body {
            code: &self.code[range],
            entries: &self.entries[entry],
        })
    }

    #[inline]
    pub(super) fn position(&self, index: usize, offset: u32) -> Option<u32> {
        let [start, end] = self.rows.get(index..)?.first_chunk::<2>()?;
        let pos = start.end.checked_add(offset)?;
        (pos < end.end).then_some(pos)
    }

    #[inline]
    pub(super) fn instruction(&self, pos: u32) -> Option<&Instruction> {
        self.code.get(pos as usize)
    }

    pub(super) fn code_mut(&mut self, i: usize) -> Option<&mut [Instruction]> {
        let (range, _) = self.row(i)?;
        Some(&mut self.code[range])
    }
}

// Decode even the general form directly into the same buffer. A failed
// sequence drops the entire unpublished image, including any partial row.
fn append_code<'a>(source: &'a [u8], code: &mut Vec<Instruction>) -> Option<&'a [u8]> {
    use serde::{Deserializer, de::SeqAccess};

    struct Append<'a>(&'a mut Vec<Instruction>);

    impl<'de> serde::de::Visitor<'de> for Append<'_> {
        type Value = ();

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a sequence of instructions")
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<(), A::Error> {
            while let Some(op) = seq.next_element()? {
                self.0.push(op);
            }
            Ok(())
        }
    }

    let mut input = postcard::Deserializer::from_bytes(source);
    input.deserialize_seq(Append(code)).ok()?;
    input.finalize().ok()
}

// Repeated expansions refer mostly to nearby preceding initializer
// slots. A relative read survives translation of the whole block and
// gives deflate the same bytes at each expansion. Wrapping subtraction
// is its own inverse for every usize, even before link checks readiness.
#[derive(Serialize, Deserialize)]
enum Operand<'a> {
    Read(usize),
    Number(i64),
    Bit(bool),
    Text(&'a str),
    Float(u64),
}

impl<'a> Operand<'a> {
    fn save(i: &'a Instruction, base: usize) -> Option<Self> {
        Some(match i {
            Instruction::Capture(slot) => Self::Read(base.wrapping_sub(*slot)),
            Instruction::Push(Value::Num(n)) => Self::Number(i64::try_from(n).ok()?),
            Instruction::Push(Value::Bit(b)) => Self::Bit(*b),
            Instruction::Push(Value::Text(s)) => Self::Text(s),
            Instruction::Push(Value::Float(bits)) => Self::Float(*bits),
            _ => return None,
        })
    }

    #[inline]
    fn load(self, base: usize) -> Instruction {
        Instruction::Push(match self {
            Self::Read(distance) => return Instruction::Capture(base.wrapping_sub(distance)),
            Self::Number(n) => Value::Num(n.into()),
            Self::Bit(b) => Value::Bit(b),
            Self::Text(s) => Value::Text(s.into()),
            Self::Float(bits) => Value::Float(bits),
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
        assert!(Image::load_print(&bytes, original.initializers + 1).is_none());
        let restored = Image::load_print(&bytes, original.initializers).unwrap();
        assert_eq!(original.initializers, restored.initializers);
        assert_eq!(original.bodies.len(), restored.bodies.len());
        let mut saved = vec![];
        restored.save_print(&mut saved).unwrap();
        assert_eq!(bytes, saved);
        for (old, new) in original.bodies.iter().zip(restored.bodies.iter()) {
            for i in 0..KINDS.len() {
                assert_eq!(old.entries[i], new.entries[i]);
            }
            assert_eq!(
                postcard::to_io(&old.code, vec![]).unwrap(),
                postcard::to_io(&new.code, vec![]).unwrap()
            );
        }
        assert!(Image::load_print(&bytes[..bytes.len() - 1], original.initializers).is_none());
        bytes.push(0);
        assert!(Image::load_print(&bytes, original.initializers).is_none());
    }

    #[test]
    fn compact_expressions_keep_their_bytes_and_generic_fallbacks() {
        use Instruction::*;
        let body = |code| Body {
            entries: Entries::scalar(Union::ALL),
            code,
        };
        let cases = [
            (ATOM, vec![Push(Value::Text("茶".into())), Return]),
            (ATOM, vec![Push(Value::Bit(false)), Return]),
            (
                ATOM,
                vec![Push(Value::Float(0xfff8_0000_0000_0123)), Return],
            ),
            (
                BINARY,
                vec![
                    Capture(0),
                    Push(Value::Num(i64::MIN.into())),
                    Instruction::Op(super::Op::Sub),
                    Return,
                ],
            ),
            (
                BINARY,
                vec![
                    Capture(usize::MAX),
                    Capture(5),
                    Instruction::Op(super::Op::TextLess),
                    Return,
                ],
            ),
            (
                SELECT,
                vec![
                    Capture(1),
                    JumpUnless(4),
                    Push(Value::Text("été".into())),
                    Jump(5),
                    Capture(0),
                    Return,
                ],
            ),
            (
                SELECT,
                vec![
                    Push(Value::Bit(true)),
                    JumpUnless(4),
                    Capture(2),
                    Jump(5),
                    Push(Value::Float((-0.0_f64).to_bits())),
                    Return,
                ],
            ),
            (
                CODE,
                vec![
                    Capture(1),
                    JumpUnless(3),
                    Capture(2),
                    Jump(5),
                    Capture(0),
                    Return,
                ],
            ),
            (
                CODE,
                vec![
                    Capture(2),
                    Push(Value::Num((i64::MAX as i128 + 1).into())),
                    Instruction::Op(super::Op::Add),
                    Return,
                ],
            ),
        ];
        for (tag, code) in cases {
            let original = Image {
                initializers: 2,
                layouts: Layouts::new(),
                bodies: vec![
                    body(vec![Load(0), Return]),
                    body(vec![Capture(0), Return]),
                    body(code),
                ]
                .into(),
            };
            let mut bytes = vec![];
            original.save_print(&mut bytes).unwrap();
            let mut prefix = postcard::to_stdvec(&(2usize, Layouts::new(), 3usize)).unwrap();
            prefix.extend(postcard::to_stdvec(&(CODE | MASK, original.bodies.at(0).code)).unwrap());
            prefix.extend([READ | MASK, 0]);
            let tail = bytes.strip_prefix(prefix.as_slice()).unwrap();
            assert_eq!(tail[0], tag | MASK);
            let loaded = Image::load_print(&bytes, original.initializers).unwrap();
            assert_eq!(
                postcard::to_stdvec(original.bodies.at(2).code).unwrap(),
                postcard::to_stdvec(loaded.bodies.at(2).code).unwrap()
            );
            for end in prefix.len()..bytes.len() {
                assert!(Image::load_print(&bytes[..end], original.initializers).is_none());
            }
        }
    }

    #[test]
    fn adjacent_empty_and_long_bodies_round_trip_across_buffer_growth() {
        let bodies = [0, 0, 1, 127, 128, 0, 2].map(|length| Body {
            entries: Entries::scalar(Union::NEVER),
            code: (0..length).map(Instruction::Load).collect::<Vec<_>>(),
        });
        let image = Image {
            initializers: 0,
            layouts: Layouts::new(),
            bodies: Vec::from(bodies).into(),
        };
        let mut bytes = vec![];
        image.save_print(&mut bytes).unwrap();
        let loaded = Image::load_print(&bytes, 0).unwrap();
        assert_eq!(
            serde_json::to_vec(&image).unwrap(),
            serde_json::to_vec(&loaded).unwrap()
        );
        for end in 0..bytes.len() {
            assert!(Image::load_print(&bytes[..end], 0).is_none());
        }
    }

    #[test]
    fn unassigned_tags_are_rejected() {
        let mut record = postcard::to_io(&(0_usize, Layouts::new(), 1_usize), vec![]).unwrap();
        let tag = record.len();
        record.extend([READ, 4]);
        assert!(Image::load_print(&record, 0).is_some());
        for invalid in (NUMBER | MASK) + 1..FULL {
            record[tag] = invalid;
            assert!(Image::load_print(&record, 0).is_none());
        }
    }
}
