//! Manuscript revisions can change literals and host replies without
//! changing a PC. Use the actual text operands, never the PC. See
//! Yulang.PrimitiveMemo.replay for the collision and replay invariant.
use super::{Call, Exit, List, Op, Slot, Value};
use std::{
    hash::{BuildHasher, RandomState},
    sync::Arc,
};

const BUCKETS: usize = 256;

#[derive(Default)]
pub(crate) struct Memo {
    hash: RandomState,
    entries: Vec<Option<Entry>>,
    decimals: Option<DecimalColumn>,
    #[cfg(test)]
    pub(crate) decimal_hits: usize,
    #[cfg(test)]
    pub(crate) hits: usize,
}

struct Entry {
    op: Op,
    text: Arc<str>,
    separator: Option<Arc<str>>,
    result: Box<[Slot]>,
}

// The input may be a slice of a much larger argument list. Keep just
// the decimal fields, never the owner or a variable prefix of math text.
struct DecimalColumn {
    fields: Box<[Arc<str>]>,
    values: List,
}

impl DecimalColumn {
    fn matches(&self, items: &[Value]) -> bool {
        self.fields.len() == items.len()
            && self.fields.iter().zip(items).all(
                |(old, item)| matches!(item, Value::Text(s) if Arc::ptr_eq(old, s) || old == s),
            )
    }

    fn remember(items: &[Value], values: &List) -> Option<Self> {
        // At most 128 KiB of digit strings, with bounded integer sizes.
        // Empty output is the failure sentinel, not a reusable prefix.
        if items.len() > 4096 || values.slice().is_empty() {
            return None;
        }
        let fields = items
            .iter()
            .map(|item| match item {
                Value::Text(s) if s.len() <= 32 => Some(s.clone()),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self {
            fields,
            values: values.clone(),
        })
    }
}

impl Memo {
    // Bound both key bytes and result cardinality. A long paragraph
    // with no line break has just one piece.
    pub(super) fn run(
        &mut self,
        call: &Call,
        inputs: &[Slot],
        outputs: &mut [Slot],
    ) -> Option<Exit<()>> {
        let arg = |i: usize| match &inputs.get(call.args[i])?.atom()?.value {
            Value::Text(text) => Some(text),
            _ => None,
        };
        let sep = match call.op {
            Op::Decimals => return self.column(call, inputs, outputs),
            Op::Length | Op::Decimal | Op::LineExtent | Op::LineCount => None,
            Op::Split | Op::Partition => Some(arg(1)?),
            _ => return call.calculate(inputs, outputs),
        };
        let text = arg(0)?;
        if text.len() + sep.map_or(0, |s| s.len()) > 4096 {
            return call.calculate(inputs, outputs);
        }
        let key = (call.op, text, sep);
        let buckets = if self.entries.is_empty() {
            BUCKETS
        } else {
            self.entries.len()
        };
        let i = self.hash.hash_one(key) as usize % buckets;
        if let Some(Some(e)) = self.entries.get(i)
            && (e.op, &e.text, e.separator.as_ref()) == key
        {
            outputs.clone_from_slice(&e.result);
            #[cfg(test)]
            {
                self.hits += 1;
            }
            return Some(Exit::Return(()));
        }
        let result = call.calculate(inputs, outputs)?;
        if matches!(result, Exit::Return(())) {
            // Split produces a single leaf, so this does not flatten a tree.
            if matches!(outputs, [Slot::List(xs)] if xs.slice().len() > 513) {
                return Some(result);
            }
            if self.entries.is_empty() {
                self.entries.resize_with(BUCKETS, || None);
            }
            self.entries[i] = Some(Entry {
                op: call.op,
                text: text.clone(),
                separator: sep.cloned(),
                result: outputs.into(),
            });
        }
        Some(result)
    }

    // ScriptBatches.reuse_fields_exact. The VM has already logged the
    // write for this run. Only the pure, ordered conversion is omitted.
    fn column(&mut self, call: &Call, inputs: &[Slot], outputs: &mut [Slot]) -> Option<Exit<()>> {
        let Slot::List(source) = inputs.get(call.args[0])? else {
            return None;
        };
        let items = source.slice();
        if let Some(old) = &self.decimals
            && old.matches(items)
        {
            *outputs.first_mut()? = Slot::List(old.values.clone());
            #[cfg(test)]
            {
                self.decimal_hits += 1;
            }
            return Some(Exit::Return(()));
        }
        let result = call.calculate(inputs, outputs)?;
        if let (Exit::Return(()), [Slot::List(values)]) = (&result, outputs) {
            self.decimals = DecimalColumn::remember(items, values);
        }
        Some(result)
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_must_compare_all_operands_and_the_opcode() {
        let mut memo = Memo {
            entries: vec![None],
            ..Default::default()
        };
        let mut check = |op: Op, s: &str, sep: &str| {
            let call = Call {
                op,
                args: [0, 1, 0],
                result: 2,
            };
            let inputs = [s, sep].map(|s| Slot::scalar(Value::Text(s.into())));
            let mut out = vec![Slot::scalar(Value::Bit(false)); op.signature().1.len()];
            let mut plain = out.clone();
            assert!(matches!(
                call.calculate(&inputs, &mut plain),
                Some(Exit::Return(()))
            ));
            let old = memo.hits;
            for hits in [old, old + 1] {
                out.fill(Slot::scalar(Value::Bit(false)));
                assert!(matches!(
                    memo.run(&call, &inputs, &mut out),
                    Some(Exit::Return(()))
                ));
                assert_eq!(memo.hits, hits);
                for (got, want) in out.iter().zip(&plain) {
                    match (got, want) {
                        (Slot::List(a), Slot::List(b)) => assert_eq!(a.slice(), b.slice()),
                        _ => assert_eq!(got.atom().unwrap().value, want.atom().unwrap().value),
                    }
                }
            }
        };
        check(Op::Split, &"段落".repeat(140), "\r\n");
        check(Op::Split, &"段落".repeat(140), "\n");
        check(Op::Split, &"段落\r\n".repeat(140), "\r\n");
        check(Op::Split, "前:後", ":");
        check(Op::Split, "前:後", "後");
        check(Op::Partition, "前:後", "後");
        check(Op::Partition, "前:後", ":");
        check(Op::Partition, "前後", ":");
        check(Op::Length, "e\u{301}\r\n", "");
        check(Op::LineCount, "e\u{301}\r\n", "");
        check(Op::LineExtent, "e\u{301}\r\n", "");
        check(Op::Decimal, "900719925474099312345678901", "");
        check(Op::Decimal, "invalid", "");
    }

    #[test]
    fn decimal_columns_require_the_same_fields_and_keep_only_bounded_successes() {
        let mut memo = Memo::default();
        let call = Call {
            op: Op::Decimals,
            args: [0; 3],
            result: 1,
        };
        let mut check = |items: Vec<Value>, hits, stored| {
            let inputs = [Slot::List(List::leaf(items))];
            let mut out = [Slot::scalar(Value::Bit(false))];
            let mut plain = out.clone();
            assert!(matches!(
                call.calculate(&inputs, &mut plain),
                Some(Exit::Return(()))
            ));
            assert!(matches!(
                memo.run(&call, &inputs, &mut out),
                Some(Exit::Return(()))
            ));
            let ([Slot::List(got)], [Slot::List(expected)]) = (out, plain) else {
                panic!("expected decimal lists")
            };
            assert_eq!(got.slice(), expected.slice());
            assert_eq!(memo.decimal_hits, hits);
            assert_eq!(memo.decimals.is_some(), stored);
            got
        };
        let pair = |a: &str, b: &str| vec![Value::Text(a.into()), Value::Text(b.into())];
        let first = check(pair("1", "23"), 0, true);
        let same = check(pair("1", "23"), 1, true);
        assert!(std::ptr::eq(first.slice(), same.slice()));
        check(pair("12", "3"), 1, true);
        check(pair("3", "12"), 1, true);
        check(pair("3", "+12"), 1, true);
        check(pair("3", "invalid"), 1, false);
        check(pair("3", "invalid"), 1, false);
        check(pair("3", &"9".repeat(32)), 1, true);
        check(pair("3", &"9".repeat(33)), 1, false);
        check(vec![Value::Text("2".into()); 4096], 1, true);
        check(vec![Value::Text("2".into()); 4097], 1, false);
        check(vec![], 1, false);
        assert_eq!(
            first.slice(),
            &[Value::Num(1.into()), Value::Num(23.into())]
        );
    }

    #[test]
    fn many_pieces_bypass_storage() {
        let mut memo = Memo::default();
        let split = Call {
            op: Op::Split,
            args: [0, 1, 0],
            result: 2,
        };
        let inputs = [
            Slot::scalar(Value::Text(".".repeat(513).into())),
            Slot::scalar(Value::Text(".".into())),
        ];
        let mut out = [Slot::scalar(Value::Bit(false))];
        assert!(matches!(
            memo.run(&split, &inputs, &mut out),
            Some(Exit::Return(()))
        ));
        assert!(matches!(&out[0],Slot::List(xs) if xs.slice().len()==514));
        assert!(memo.entries.is_empty());
    }
}
