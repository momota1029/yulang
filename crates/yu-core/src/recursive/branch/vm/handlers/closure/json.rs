//! JSON is a pure operation. The compiler supplies the recipes for one
//! checked value family, the pair of an object member, and both results.
use super::*;
use crate::{interval::Base, recursive::branch::Value};
use serde_json::value::RawValue;
mod read;
mod write;

#[derive(Clone)]
pub(crate) struct JsonCall {
    pub from: usize,
    pub to: usize,
    pub parse: bool,
    pub success: usize,
    pub failure: usize,
    pub null: usize,
    pub boolean: usize,
    pub number: usize,
    pub string: usize,
    pub array: usize,
    pub object: usize,
    pub pair: usize,
}

fn pack(tag: usize, fields: impl Into<Box<[Slot]>>) -> Slot {
    Slot::Closure(Rc::new(Closure {
        tag,
        fields: Fields::Pack(fields.into()),
    }))
}

fn text(s: impl Into<Arc<str>>) -> Slot {
    Slot::scalar(Value::Text(s.into()))
}

fn string(s: &Slot) -> Option<&str> {
    let Value::Text(s) = &s.atom()?.value else {
        return None;
    };
    Some(s)
}

impl JsonCall {
    pub(super) fn valid(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let slot = |i, ty| match ty {
            None => mask(i).is_some() && kind(i) == Kind::Closure,
            Some(base) => mask(i) == Some(Union::atom(base)) && kind(i) == Kind::Scalar,
        };
        let shape = |tag, fields: &[Option<Base>]| {
            tag < pc
                && Closing::recipe(steps, tag).is_some_and(|layout| {
                    layout.len() == fields.len()
                        && layout
                            .iter()
                            .zip(fields)
                            .all(|(s, t)| matches!(*s,Source::Cell(i) if slot(i,*t)))
                })
        };
        let text = Some(Base::Str);
        let slice = [None, Some(Base::Int), Some(Base::Int)];
        let mut tags = [
            self.success,
            self.failure,
            self.null,
            self.boolean,
            self.number,
            self.string,
            self.array,
            self.object,
            self.pair,
        ];
        tags.sort_unstable();
        tags.windows(2).all(|pair| pair[0] != pair[1])
            && slot(self.from, self.parse.then_some(Base::Str))
            && slot(self.to, None)
            && shape(self.success, &[(!self.parse).then_some(Base::Str)])
            && shape(self.failure, &[text])
            && shape(self.null, &[])
            && shape(self.boolean, &[Some(Base::Bool)])
            && shape(self.number, &[text])
            && shape(self.string, &[text])
            && shape(self.array, &slice)
            && shape(self.object, &slice)
            && shape(self.pair, &[text, None])
    }

    pub(super) fn run(&self, pc: usize, input: &Slot) -> Option<Slot> {
        let result = if self.parse {
            self.read(pc, string(input)?)
        } else {
            self.write(input)?.map(text)
        };
        Some(match result {
            Ok(x) => pack(self.success, [x]),
            Err(why) => pack(self.failure, [text(why)]),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const JSON: JsonCall = JsonCall {
        from: 0,
        to: 1,
        parse: true,
        success: 1,
        failure: 2,
        null: 3,
        boolean: 4,
        number: 5,
        string: 6,
        array: 7,
        object: 8,
        pair: 9,
    };

    fn round_trip(input: &str) -> String {
        let value = JSON.read(10, input).unwrap();
        JSON.write(&value).unwrap().unwrap()
    }

    #[test]
    fn repeated_members_and_large_numbers_are_lexical() {
        let input =
            r#" { "a" : -0, "a" : [1.00,1E+0009,1e9999999,null,false,true], "" : { "a": [] } } "#;
        assert_eq!(
            round_trip(input),
            r#"{"a":-0,"a":[1.00,1E+0009,1e9999999,null,false,true],"":{"a":[]}}"#
        );
        let raw = "9".repeat(8192);
        assert_eq!(round_trip(&raw), raw);
        assert_eq!(
            round_trip(r#"{"\u3042":"\uD83C\uDF41","\"":"\n\u0000\\\/"}"#),
            r#"{"あ":"🍁","\"":"\n\u0000\\/"}"#,
        );
    }

    #[test]
    fn one_complete_value_and_valid_unicode_are_required() {
        for input in [
            "",
            " ",
            "00",
            "0.",
            "+1",
            "1.e3",
            "1e+",
            "NaN",
            "false[]",
            "[,]",
            "[0,]",
            "{a:3}",
            "{\"a\":}",
            r#""\q""#,
            r#""\ud800""#,
            r#"{"\uDC00":0}"#,
            "\"a\nb\"",
        ] {
            assert!(JSON.read(10, input).is_err(), "{input:?}");
        }
    }

    #[test]
    fn a_number_constructor_must_cover_the_exact_token() {
        for s in [
            "", "01", "3 ", " 3", "[]", "-.1", "--3", "1,2", "null", "0.3e", "-0\n", r#""2""#,
        ] {
            let value = pack(JSON.number, [text(s)]);
            assert!(JSON.write(&value).unwrap().is_err(), "{s:?}");
        }
    }

    #[test]
    fn nesting_does_not_use_the_host_call_stack() {
        let depth = 25_000;
        let source = format!("{}false{}", "[".repeat(depth), "]".repeat(depth));
        assert_eq!(round_trip(&source), source);
    }
}
