//! Type inputs for closed literals and functions which return them.
//! Preserve each constraint-producing fact. Runtime literals are still
//! compiled from their own nodes, including validation and conversion.
use super::super::super::product as records;
use super::*;
use crate::effect::nominal::syntax::expressions::strip;

#[derive(PartialEq, Eq, Hash)]
pub(super) enum Constant {
    Scalar {
        arity: usize,
        base: Base,
    },
    Construct {
        arity: usize,
        owner: String,
        fields: Vec<(String, Base)>,
    },
}

fn scalar(node: &Node) -> Option<Base> {
    match node.kind() {
        K::IntegerLiteral => Some(Base::Int),
        K::FloatLiteral => Some(Base::Float),
        K::IdentifierExpression if matches!(plain_identifier(node)?, "true" | "false") => {
            Some(Base::Bool)
        }
        K::StringLiteral if !node.children().any(|c| c.kind() == K::StringInterpolation) => {
            Some(Base::Str)
        }
        _ => None,
    }
}

impl Constant {
    // Keep the actual unary producer outside the key so a cache hit
    // can attach its result layout to the current source occurrence.
    pub(super) fn read(d: &Driver<'_>, position: usize, arg: Node) -> Option<(Self, Option<Node>)> {
        let node = match arg.kind() {
            K::ParenthesizedExpression if !records::comma(&arg) => {
                single(&one(&arg, K::OperatorChain).ok()?).ok()?
            }
            _ => arg,
        };
        if node.kind() != K::LambdaExpression {
            return Some((
                Self::Scalar {
                    arity: 0,
                    base: scalar(&node)?,
                },
                None,
            ));
        }
        // No pattern, annotation, default or local name can influence
        // resolution in the body of an all-wildcard lambda.
        let mut arity = 0;
        for p in lambda::parameters(&node) {
            if !matches!(p, lambda::Parameter::Name(t) if t.text() == "_") {
                return None;
            }
            arity += 1;
        }
        let body = node.last_child()?;
        if arity == 0 || body.kind() != K::OperatorChain {
            return None;
        }
        let chain = strip(&body).ok()?;
        let mut parts = chain.children();
        let head = parts.next()?;
        let producer = (arity == 1).then_some(node);
        let Some(arg) = parts.next() else {
            return Some((
                Self::Scalar {
                    arity,
                    base: scalar(&head)?,
                },
                producer,
            ));
        };
        if head.kind() != K::IdentifierExpression
            || arg.kind() != K::MlArgument
            || parts.next().is_some()
        {
            return None;
        }
        let name = plain_identifier(&head)?;
        if matches!(name, "true" | "false" | "ref") {
            return None;
        }
        let link = d.link?;
        let owner = if link.flat {
            if d.lib.escapes.handlers.contains_key(name)
                || d.global_at(Some(position), name, &head).ok()?.is_some()
                || d.attached.fold_item(name).is_some()
            {
                return None;
            }
            name
        } else {
            link.local_structure(Some(position), name, &head).ok()??
        };
        let layout = d.attached.layouts.get(owner)?;
        if layout.arrows || layout.positional || !d.bundled.visible(owner, &head) {
            return None;
        }
        let record = records::argument_record(&single(&arg).ok()?)?;
        let mut fields = Vec::new();
        for stmt in record
            .children()
            .filter(|c| c.kind() != K::BlockStatementSeparator)
        {
            let (key, rhs) = records::entry(&stmt).ok()?;
            if rhs.kind() != K::OperatorChain {
                return None;
            }
            let literal = single(&strip(&rhs).ok()?).ok()?;
            fields.push((key?, scalar(&literal)?));
        }
        Some((
            Self::Construct {
                arity,
                owner: owner.to_owned(),
                fields,
            },
            producer,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DOC: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/yumark_inline_tree.yu"
    ));

    #[test]
    fn repeated_producers_skip_solving_without_sharing_runtime_values() {
        let lib = Prelude::standard().unwrap();
        let mut leaves = String::new();
        for i in 0..32 {
            leaves.push_str(&format!(
                "my word{i} = leaf(\\_ -> word {{text:\"{i}\",}})\n"
            ));
        }
        let src = DOC
            .replace("my a = leaf", &format!("{leaves}my a = leaf"))
            .replace(
                "my doc = branch a: branch b c",
                "my doc = branch word0 word31",
            );
        let (image, _) = lib.inspect_script(src.into()).unwrap();
        // 32 generated words plus the original A. The two effectful
        // callbacks in the example cannot reuse this entry.
        assert_eq!(image.constant_hits, 32);
        let mut out = Vec::new();
        image.run(&mut out, 128).unwrap();
        assert_eq!(out, b"ready\n(0|31)\n(0|31)\n2\n");
    }

    #[test]
    fn scalar_prefixes_keep_call_modes_and_individual_arguments() {
        let src = r#"my keep x y = x
my a = keep true
my b = keep false
my c = keep(true)
my d = keep(false)
my e = keep(42)
my f = keep(43)
(a(), b(), c(), d(), e(), f())"#;
        let image = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        assert_eq!(image.constant_hits, 3);
        assert_eq!(
            image.run(&mut Vec::new(), 128).unwrap(),
            ["(true, false, true, false, 42, 43)"]
        );
    }

    #[test]
    fn invalid_unused_field_after_a_hit_is_still_checked() {
        let src = DOC.replace(
            "my b = leaf",
            r#"my more = leaf (\_ -> word {text:"ok",})
my broken = leaf (\_ -> word {text:1,})
my b = leaf"#,
        );
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
        let start = src.find("my broken").unwrap();
        assert!((start..src.find("my b = leaf").unwrap()).contains(&err.range.start));
    }

    #[test]
    fn different_domains_and_effectful_or_captured_producers_miss() {
        let src = r#"my delay f x = f x
my first = delay (\_ -> 1)
my second = delay (\_ -> 2)
my text = delay (\_ -> "abc")
my flag = delay (\_ -> true)
my more = delay (\_ -> 1.0)
my captured = 42
my interpolated = delay (\_ -> "v%{captured}")
my read = delay (\_ -> captured)
my log = delay (\_ -> {say "once"; 7})
my arg = delay (\x -> x)
(first(), second(), text(), flag(), more(), interpolated(), read(), log(), arg 3)"#;
        let image = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        assert_eq!(image.constant_hits, 1);
        let mut out = Vec::new();
        assert_eq!(
            image.run(&mut out, 128).unwrap(),
            [r#"(1, 2, "abc", true, 1.0, "v42", 42, 7, 3)"#]
        );
        assert_eq!(out, b"once\n");
    }
}
