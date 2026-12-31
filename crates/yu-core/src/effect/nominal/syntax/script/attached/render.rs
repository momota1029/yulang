//! Check and specialize closed string members in one pass. The same
//! check certifies independence from captures for render fragment replay.
use super::*;
use crate::effect::nominal::syntax::{
    branch::condition::{self, Group},
    format,
    message::Part,
    operators::Infix,
};

impl Catalog {
    pub(in super::super) fn closed_text(
        &self,
        d: &Driver<'_>,
        owner: &str,
        method: &str,
        site: &Node,
    ) -> Option<Rc<TextMember>> {
        let (role, contract) = self.renderer(method, site)?;
        if contract.wrapper.is_some() || role.unary.is_some() {
            return None;
        }
        let layout = self.layouts.get(owner)?;
        let rule = layout
            .dictionary(role.id, InputKey::Fixed(Base::Str))
            .ok()?;
        if !rule.needs.is_empty() {
            return None;
        }
        let Method::Computed(i) = rule.bodies.get(method)? else {
            return None;
        };
        let body = self.bodies.get(*i)?;
        if body.second.is_some() {
            return None;
        }
        self.direct_text(d, body)
    }

    pub(in super::super) fn closed_join(
        &self,
        d: &Driver<'_>,
        owner: &str,
        site: &Node,
    ) -> Option<Rc<TextMember>> {
        let layout = self.layouts.get(owner)?;
        let (join, _) = self.join_inline(site)?;
        if self.inherited(&join.name).next().is_some() {
            return None;
        }
        let pair = join
            .unary_instance(&ReceiverKey::Nominal(layout.id, owner.into()))
            .ok()?;
        let (_, j) = pair.methods.iter().find(|(m, _)| m.name == "join_inline")?;
        let body = self.bodies.get(*j)?;
        body.second.as_ref()?;
        self.direct_text(d, body)
    }

    // The table has fixed the input and projected output. Each operand
    // must independently synthesize str with an empty row. There is no
    // unknown left to solve, and no call, capture or site to publish.
    pub(in super::super) fn direct_text(
        &self,
        d: &Driver<'_>,
        body: &Body,
    ) -> Option<Rc<TextMember>> {
        if let Some(checked) = body.checked.get() {
            return match checked {
                Calls::Text(code) => Some(code.clone()),
                _ => None,
            };
        }
        if !matches!(
            (&body.input, &body.second),
            (Input::Key(InputKey::Fixed(Base::Str)), None) | (Input::Nominal, Some(_))
        ) || !matches!(body.output, Output::Direct(Column::Fixed(Base::Str)))
            || !body.needs.is_empty()
            || body.wrapper.is_some()
            || body.ordinary.is_some()
            || !body.declared.is_empty()
            || !body.projected.is_empty()
            || body.expr.kind() != K::OperatorChain
            || self.layouts.get(&body.owner)?.arity != 0
        {
            return None;
        }
        let ns = body.expr.children().collect::<Vec<_>>();
        let group = condition::parse_in(d.lib, d.link, &ns, &body.expr).ok()?;
        let code = Rc::new(TextMember {
            site: body.expr.clone(),
            code: TextCode::build(group, body)?,
        });
        #[cfg(test)]
        BUILT.update(|n| n + 1);
        let _ = body.checked.set(Calls::Text(code.clone()));
        Some(code)
    }
}

// DirectDictionary.exact. A plan contains formal positions and literals,
// never argument values, VM slots or a receiver from a previous call.
pub(in super::super) struct TextMember {
    site: Node,
    code: TextCode,
}

impl TextMember {
    pub(in super::super) fn apply(
        &self,
        d: &mut Driver<'_>,
        first: &Expr,
        second: Option<&Expr>,
    ) -> Check<Data> {
        #[cfg(test)]
        APPLIED.update(|n| n + 1);
        d.with_call(&self.site, |d| {
            let expr = self.code.emit(d, first, second);
            Ok(Data::Scalar(Base::Str, expr))
        })
    }
}

enum TextCode {
    First,
    Second,
    Literal(Expr),
    Append(Box<TextCode>, Box<TextCode>),
}

impl TextCode {
    fn build(group: Group<'_>, body: &Body) -> Option<Self> {
        match group {
            Group::Operand([n]) if n.kind() == K::IdentifierExpression => {
                let name = plain_identifier(n)?;
                if matches!(name, "_" | "true" | "false" | "ref") || name == body.receiver {
                    None
                } else if name == body.argument {
                    Some(Self::First)
                } else if Some(name) == body.second.as_deref() {
                    Some(Self::Second)
                } else {
                    None
                }
            }
            Group::Operand([n]) if n.kind() == K::StringLiteral => {
                let parts = format::parts(n)
                    .ok()?
                    .into_iter()
                    .map(|part| match part {
                        Part::Text(t) => Some(Expr::Literal(Value::Text(t))),
                        Part::Value(_) => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Self::Literal(product::join(parts.into_iter())))
            }
            Group::Binary(Infix::Add, l, r) => Some(Self::Append(
                Box::new(Self::build(*l, body)?),
                Box::new(Self::build(*r, body)?),
            )),
            _ => None,
        }
    }

    fn emit(&self, d: &mut Driver<'_>, first: &Expr, second: Option<&Expr>) -> Expr {
        match self {
            Self::First => first.clone(),
            Self::Second => second.expect("checked pair member").clone(),
            Self::Literal(e @ Expr::Literal(_)) => e.clone(),
            Self::Literal(e) => d.push(e.clone(), Event::Private),
            Self::Append(l, r) => {
                let left = l.emit(d, first, second);
                let right = r.emit(d, first, second);
                d.push(product::append(left, right), Event::Private)
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    static BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static APPLIED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn direct_members_keep_the_original_code_and_repeat_each_draw() {
    let src = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../notes/verification/2026-12-16-type-sharing/quotation.yu"
    ));
    let header = src.split_once("my eq =").unwrap().0;
    let header = header.replace(r#""<span>" + s + "</span>""#, r#""[\t" + s + s + "]""#);
    let program = r#"my word () = { say "effect"; "X" }
my render () = (html {tag:0,}).render (manuscript::get())
say (render())
say (render())
...
A\word();B"#;
    let ordinary = header
        .lines()
        .map(|line| {
            if line.starts_with("    our f.")
                && let Some((head, body)) = line.split_once(" = ")
            {
                format!("{head} = ({body})\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect::<String>();
    let compile = |defs: &str| {
        BUILT.set(0);
        APPLIED.set(0);
        let script = Prelude::standard()
            .unwrap()
            .compile_script(format!("{defs}{program}").into())
            .unwrap();
        let mut output = Vec::new();
        script.run(&mut output, 256).unwrap();
        (
            (BUILT.get(), APPLIED.get()),
            serde_json::to_vec(script.code.image()).unwrap(),
            output,
        )
    };
    let (counts, image, out) = compile(&header);
    assert_eq!(counts, (3, 12));
    assert_eq!(
        out,
        "effect\n<p>([\tAA]|([\tXX]|[\tBB]))</p>\n"
            .repeat(2)
            .as_bytes()
    );
    let (counts, reference, expected) = compile(&ordinary);
    assert_eq!(counts, (0, 0));
    assert_eq!(out, expected);
    assert_eq!(image, reference);
}
