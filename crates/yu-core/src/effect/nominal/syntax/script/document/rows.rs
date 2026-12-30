//! Only literal paper blocks may move between the fixed runs. A heading
//! keeps its ordinary projected call. The level, reference and title come from
//! columns, after checking the projection produced by yumark::heading.
use super::super::super::{format, message::Part};
use super::*;
use yumark::Paragraph;

#[derive(Clone)]
pub(in super::super) struct Heading {
    head: Node,
    args: [Node; 3],
}

fn argument(n: &Node, kind: K) -> Option<Node> {
    if n.kind() != K::MlArgument {
        return None;
    }
    let chain = one(n, K::OperatorChain).ok()?;
    let mut children = chain.children();
    let value = children.next()?;
    (value.kind() == kind && children.next().is_none()).then_some(value)
}

impl Heading {
    fn read(n: &Node, site: Arc<str>) -> Option<(Self, Row)> {
        let chain = one(n, K::OperatorChain).ok()?;
        let mut children = chain.children();
        let head = children.next()?;
        if head.kind() != K::IdentifierExpression
            || head.first_token()?.kind() != K::YmHeadingMarker
        {
            return None;
        }
        let args = [children.next()?, children.next()?, children.next()?];
        let level = argument(&args[0], K::IntegerLiteral)?.first_token()?;
        let key = argument(&args[1], K::StringLiteral)?;
        let title = argument(&args[2], K::StringLiteral)?;
        if level.kind() != K::YmHeadingMarker
            || level.text().is_empty()
            || !level.text().bytes().all(|b| b == b'#')
            || title.first_token()?.kind() != K::YmText
            || children.next().is_some()
        {
            return None;
        }
        let parts = format::parts(&title).ok()?;
        let [Part::Text(text)] = parts.as_slice() else {
            return None;
        };
        let name = if key.text_range().is_empty() {
            Arc::from("")
        } else {
            let pieces = format::parts(&key).ok()?;
            let [Part::Text(name)] = pieces.as_slice() else {
                return None;
            };
            name.clone()
        };
        Some((
            Self { head, args },
            Row {
                kind: Arc::from(level.text()),
                key: name,
                value: text.clone(),
                site,
            },
        ))
    }
}

pub(super) struct Row {
    pub kind: Arc<str>,
    pub key: Arc<str>,
    pub value: Arc<str>,
    pub site: Arc<str>,
}

pub(super) fn block(p: &Paragraph, file: usize, heading: &mut Option<Heading>) -> Option<Row> {
    let Paragraph::Standalone(n) = p else {
        return None;
    };
    let site = marker(file, "embed", n.text_range().into()).into();
    if let Some((expr, value)) = constant_formula(n) {
        return (expr.kind() == K::BlockMathExpression).then(|| Row {
            kind: Arc::from("math"),
            key: Arc::from(""),
            value: Arc::from(value),
            site,
        });
    }
    let (projection, row) = Heading::read(n, site)?;
    heading.get_or_insert(projection);
    Some(row)
}

impl Driver<'_> {
    // Resolve the projected identifier through the ordinary lexical environment.
    // A local command or a non-strict argument needs the original invocation.
    pub(in super::super) fn draw_heading(
        &mut self,
        env: &mut Env,
        site: &Heading,
        marker: Expr,
        reference: Data,
        value: Expr,
    ) -> Check<Data> {
        let f = self.expr(env, &site.head)?;
        if !matches!(&f, Data::Function(def) if self.link.is_some_and(|link| link.in_bundled_program(&def.body)) && def.params.len() == 3)
            || (0..3).any(|i| f.computation(i).is_some())
        {
            return Err(unsupported(&site.head));
        }
        let [level, key, title] = &site.args;
        // The marker consists solely of ASCII '#', so its grapheme
        // count is the width used for projected integer literals.
        let index = self.slot(marker);
        let depth = self.string_length(index);
        let f = self.supply(env, f, depth, level)?;
        let f = self.supply(env, f, reference, key)?;
        self.supply(env, f, Data::Scalar(Base::Str, value), title)
    }
}
