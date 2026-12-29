//! Quoted.items. Only the outer document owns paragraph separators.
//! The embedded expressions keep their original CST identities and ranges.
use super::super::{Diagnostic, K, Node, one, unsupported};
use rowan::NodeOrToken;
use std::ops::Range;

#[derive(Debug)]
pub enum Document {
    Inline(Vec<Leaf>),
    Block(Vec<Paragraph>),
}

#[derive(Debug)]
pub enum Paragraph {
    Inline(Vec<Leaf>),
    Standalone(Node),
}

#[derive(Debug)]
pub enum Leaf {
    Text { value: String, span: Range<usize> },
    Embedded(Node),
}

#[derive(Default)]
struct Run {
    leaves: Vec<Leaf>,
    // The first pending newline has distinct source and visible offsets
    // when a comment or an escape precedes it.
    newline: Option<(usize, usize)>,
}

impl Run {
    fn append(&mut self, start: usize, text: &str) {
        let end = start + text.len();
        let text = super::prose(text);
        if let Some(Leaf::Text { value, span }) = self.leaves.last_mut() {
            debug_assert!(span.end <= start);
            value.push_str(&text);
            span.end = end;
        } else {
            self.leaves.push(Leaf::Text {
                value: text.into_owned(),
                span: start..end,
            });
        }
    }

    fn separate(&mut self, paragraphs: &mut Vec<Paragraph>, (end, visible): (usize, usize)) {
        if let Some(Leaf::Text { value, span }) = self.leaves.last_mut() {
            value.truncate(visible);
            span.end = end;
            if value.is_empty() {
                self.leaves.pop();
            }
        }
        self.finish(paragraphs);
    }

    fn boundary(&mut self, paragraphs: &mut Vec<Paragraph>) {
        if let Some(end) = self.newline {
            self.separate(paragraphs, end);
        } else {
            self.finish(paragraphs);
        }
    }

    fn finish(&mut self, paragraphs: &mut Vec<Paragraph>) {
        self.newline = None;
        let leaves = std::mem::take(&mut self.leaves);
        let mut content = leaves.iter().filter(|leaf| match leaf {
            Leaf::Text { value, .. } => !value.trim().is_empty(),
            Leaf::Embedded(_) => true,
        });
        match (content.next(), content.next()) {
            (None, _) => (),
            (Some(Leaf::Embedded(node)), None) => {
                paragraphs.push(Paragraph::Standalone(node.clone()))
            }
            _ => paragraphs.push(Paragraph::Inline(leaves)),
        }
    }
}

/// Segment once, before choosing a rendering format. Unsupported inline
/// constructs are diagnosed at their own node, never flattened into text.
pub fn quotation(node: &Node) -> Result<Document, Diagnostic> {
    scan(node, |_| {}, &mut Vec::new())
}

fn scan(
    node: &Node,
    mut reference: impl FnMut(u32),
    bindings: &mut Vec<(usize, Node)>,
) -> Result<Document, Diagnostic> {
    let block = match node.kind() {
        K::InlineDocumentExpression => false,
        K::BlockDocumentExpression | K::Manuscript => true,
        _ => return Err(unsupported(node)),
    };
    let doc = one(node, K::YmDoc)?;
    let mut run = Run::default();
    let mut paragraphs = Vec::new();
    // Only the storage nodes are transparent. In particular, do not
    // descend into an embedded expression (it may contain another quote).
    // A storage piece is one text/newline token or a whole reference.
    // Each owns at least one byte of the u32-sized source.
    let mut piece = 0u32;
    let mut boundary = false;
    let mut last = doc.last_token();
    while let Some(t) = &last
        && matches!(t.kind(), K::LineComment | K::BlockComment)
        && t.text_range().start() > doc.text_range().start()
    {
        last = t.prev_token();
    }
    let mut walk = doc.preorder_with_tokens();
    while let Some(event) = walk.next() {
        let rowan::WalkEvent::Enter(element) = event else {
            continue;
        };
        match element {
            NodeOrToken::Node(n) if n.kind() == K::YmDoc => continue,
            NodeOrToken::Node(n) if block && matches!(n.kind(), K::YmList | K::YmListItem) => {
                continue;
            }
            NodeOrToken::Node(n) if n.kind() == K::YmMy && block => {
                walk.skip_subtree();
                piece += 1;
                run.boundary(&mut paragraphs);
                boundary = true;
                bindings.push((
                    paragraphs.len(),
                    one(&one(&n, K::Statement)?, K::BindingStatement)?,
                ));
            }
            NodeOrToken::Node(n) if n.kind() == K::YmCommand && block => {
                reference(piece);
                piece += 1;
                walk.skip_subtree();
                run.boundary(&mut paragraphs);
                paragraphs.push(Paragraph::Standalone(one(&n, K::YmInlineRef)?));
                boundary = true;
            }
            NodeOrToken::Node(n) if n.kind() == K::YmInlineRef => {
                reference(piece);
                piece += 1;
                walk.skip_subtree();
                let display = n
                    .first_child()
                    .is_some_and(|item| item.kind() == K::UseTree)
                    || n.first_child()
                        .and_then(|chain| chain.first_child())
                        .is_some_and(|expr| {
                            expr.kind() == K::BlockMathExpression
                                || expr
                                    .first_token()
                                    .is_some_and(|t| t.kind() == K::YmHeadingMarker)
                        });
                if display {
                    if !block {
                        return Err(unsupported(&n));
                    }
                    run.boundary(&mut paragraphs);
                    paragraphs.push(Paragraph::Standalone(n));
                } else {
                    // The closing line of a fenced block can own its
                    // terminator inside an indented argument. A following
                    // empty line still ends the enclosing paragraph.
                    // Count the terminator without inventing a text leaf
                    // or changing any source offsets.
                    run.newline = (block && n.last_token().is_some_and(|t| t.kind() == K::Newline))
                        .then(|| (usize::from(n.text_range().end()), 0));
                    run.leaves.push(Leaf::Embedded(n));
                }
                boundary = display;
            }
            NodeOrToken::Node(n) => return Err(unsupported(&n)),
            NodeOrToken::Token(t) => {
                piece += 1;
                if matches!(
                    t.kind(),
                    K::LineComment | K::BlockComment | K::Whitespace | K::YmQuotePrefix
                ) {
                    continue;
                }
                // Retain the physical terminator in the CST, but not in the last leaf.
                if node.kind() == K::Manuscript
                    && t.kind() == K::Newline
                    && last.as_ref() == Some(&t)
                {
                    continue;
                }
                let start = usize::from(t.text_range().start());
                if boundary && t.kind() == K::Newline {
                    continue;
                }
                boundary = false;
                match t.kind() {
                    K::Newline if block => {
                        if let Some(end) = run.newline {
                            run.separate(&mut paragraphs, end);
                            continue;
                        }
                        run.newline = Some(match run.leaves.last() {
                            Some(Leaf::Text { span, value }) => (span.end, value.len()),
                            _ => (start, 0),
                        });
                    }
                    K::Newline => (),
                    K::YmText if t.text().trim_matches([' ', '\t']).is_empty() => (),
                    K::YmText | K::MathEscape => run.newline = None,
                    _ => return Err(unsupported(&doc)),
                }
                run.append(start, t.text());
                if t.kind() == K::MathEscape
                    && let Some(Leaf::Text { value, .. }) = run.leaves.last_mut()
                {
                    value.truncate(value.len() - 2);
                    value.push('$');
                }
            }
        }
    }
    if block {
        run.finish(&mut paragraphs);
        Ok(Document::Block(paragraphs))
    } else {
        if run.leaves.is_empty() {
            run.append(usize::from(doc.text_range().start()), "");
        }
        Ok(Document::Inline(run.leaves))
    }
}

/// Drawing an ordinary paragraph has two stages. Its inline result
/// supplies the actual key for the second dictionary.
pub(in super::super) struct RunPlan {
    pub method: &'static str,
    pub leaves: Vec<Leaf>,
    pub paragraph: bool,
}

pub(in super::super) enum Plan {
    Single(RunPlan),
    Blocks(Vec<Paragraph>),
    Scoped(Vec<Step>),
}

pub(in super::super) enum Step {
    Define(Node),
    Draw(Paragraph),
}

impl From<Paragraph> for RunPlan {
    fn from(p: Paragraph) -> Self {
        match p {
            Paragraph::Standalone(n) => Self {
                method: "render_block",
                leaves: vec![Leaf::Embedded(n)],
                paragraph: false,
            },
            Paragraph::Inline(leaves) => Self {
                method: "render_inline",
                leaves,
                paragraph: true,
            },
        }
    }
}

pub(in super::super) fn plan(node: &Node) -> Result<Plan, Diagnostic> {
    indexed_plan(node, |_| {})
}

fn indexed_plan(node: &Node, reference: impl FnMut(u32)) -> Result<Plan, Diagnostic> {
    let mut bindings = Vec::new();
    Ok(match scan(node, reference, &mut bindings)? {
        Document::Block(ps) if !bindings.is_empty() => {
            let mut steps = Vec::with_capacity(ps.len() + bindings.len());
            let mut pending = bindings.into_iter().peekable();
            for (i, p) in ps.into_iter().enumerate() {
                while let Some((_, item)) = pending.next_if(|(at, _)| *at == i) {
                    steps.push(Step::Define(item));
                }
                steps.push(Step::Draw(p));
            }
            steps.extend(pending.map(|(_, item)| Step::Define(item)));
            Plan::Scoped(steps)
        }
        Document::Inline(leaves) => Plan::Single(RunPlan {
            method: "render_inline",
            leaves,
            paragraph: false,
        }),
        Document::Block(mut ps) if ps.len() == 1 => Plan::Single(ps.pop().unwrap().into()),
        Document::Block(ps) => Plan::Blocks(ps),
    })
}

// A splice within one run cannot certify paragraph boundaries.
pub(in super::super) fn indexed_run(
    node: &Node,
    reference: impl FnMut(u32),
) -> Result<RunPlan, Diagnostic> {
    match indexed_plan(node, reference)? {
        Plan::Single(plan) => Ok(plan),
        Plan::Blocks(_) | Plan::Scoped(_) => Err(unsupported(node)),
    }
}
