//! §1.2. Project the checked, lossless CST once, before collecting names.
//! Doc declarations are trivia for every semantic consumer. Keep their
//! original bytes, including newlines, so all source offsets remain valid.
use super::{K, Node};
use rowan::{Children, GreenNode, GreenNodeData, GreenToken, NodeOrToken};

mod edit;
pub(super) use edit::{Change, Update};

#[derive(Clone)]
pub(super) struct Surface {
    pub root: Node,
    pub handlers: bool,
    pub flow: bool,
    pub time: bool,
    pub files: bool,
    pub net: bool,
    pub config: bool,
    pub testing: bool,
}

pub(super) fn project(file: &yu_syntax::ParsedFile) -> Surface {
    let mut handlers = false;
    let mut flow = false;
    let mut time = false;
    let mut files = false;
    let mut net = false;
    let mut config = false;
    let mut testing = false;
    let mut stack = vec![Frame::new(file.green())];
    let mut offset = 0;
    let root = loop {
        let frame = stack.last_mut().unwrap();
        match frame.rest.next() {
            Some(NodeOrToken::Node(node)) if documentation(node) => {
                let end = offset + usize::from(node.text_len());
                let token = GreenToken::new(K::BlockComment.into(), &file.source()[offset..end]);
                frame.replace(token.into());
                offset = end;
            }
            Some(NodeOrToken::Node(node)) => {
                handlers |= node.kind() == K::CatchArm.into();
                stack.push(Frame::new(node));
            }
            Some(NodeOrToken::Token(t)) => {
                offset += usize::from(t.text_len());
                // As for file and time, this only controls loading. Resolution
                // and dispatch use the declarations in the imported module.
                if !testing && matches!(t.text(), "assertion" | "assert" | "assert_eq") {
                    testing = true;
                }
                if t.kind() == K::Identifier.into() {
                    let kind = frame.node.kind();
                    config |= t.text() == "config"
                        && (kind == K::PathTail.into() || kind == K::TypePathTail.into());
                    net |= matches!(t.text(), "net" | "server" | "net_err")
                        && (kind == K::PathTail.into()
                            || kind == K::PatternPathTail.into()
                            || kind == K::TypePathTail.into()
                            || kind == K::IdentifierExpression.into()
                            || kind == K::IdentifierPattern.into()
                            || kind == K::TypeExpression.into());
                    files |= t.text() == "file"
                        && (kind == K::PathTail.into()
                            || kind == K::PatternPathTail.into()
                            || kind == K::TypePathTail.into()
                            || kind == K::IdentifierExpression.into()
                            || kind == K::IdentifierPattern.into()
                            || kind == K::TypeExpression.into());
                    time |= match t.text() {
                        "time" => {
                            kind == K::PathTail.into()
                                || kind == K::TypePathTail.into()
                                || kind == K::PatternPathTail.into()
                        }
                        "clock" => {
                            kind == K::IdentifierExpression.into()
                                || kind == K::IdentifierPattern.into()
                                || kind == K::TypeExpression.into()
                        }
                        _ => false,
                    };
                }
                if !flow
                    && (t.kind() == K::Identifier.into()
                        || frame.node.kind() == K::NullfixOperatorUse.into())
                {
                    flow = match t.text() {
                        "loop" => t.kind() == K::Identifier.into(),
                        "last" | "next" | "redo" => {
                            frame.node.kind() == K::NullfixOperatorUse.into()
                        }
                        _ => false,
                    };
                }
            }
            None => {
                let current = stack.pop().unwrap();
                if let Some(parent) = stack.last_mut() {
                    let kind = current.node.kind();
                    if kind == K::InlineDocumentExpression.into()
                        || kind == K::BlockDocumentExpression.into()
                    {
                        parent.replace(super::yumark::suspend(current.finish()).into());
                    } else if kind == K::YmInlineRef.into() {
                        parent.replace(super::yumark::embed(current.finish()).into());
                    } else if !current.edits.is_empty() {
                        parent.replace(current.finish().into());
                    }
                } else {
                    break Node::new_root(current.finish());
                }
            }
        }
    };
    Surface {
        root,
        handlers,
        flow,
        time,
        files,
        net,
        config,
        testing,
    }
}

// A standalone doc in a block has a Statement wrapper. Leaving an
// empty Statement behind would manufacture an extra expression.
fn documentation(node: &GreenNodeData) -> bool {
    node.kind() == K::DocCommentDeclaration.into()
        || node.kind() == K::Statement.into()
            && node
                .children()
                .find_map(NodeOrToken::into_node)
                .is_some_and(|n| n.kind() == K::DocCommentDeclaration.into())
}

type Element = NodeOrToken<GreenNode, GreenToken>;

// Copy only paths to documentation, once per parent even for long
// sequences of documented declarations. The stack is independent of
// the host call stack. Ordinary source retains its original green root.
struct Frame<'a> {
    node: &'a GreenNodeData,
    rest: Children<'a>,
    edits: Vec<(usize, Element)>,
}

impl<'a> Frame<'a> {
    fn new(node: &'a GreenNodeData) -> Self {
        Self {
            node,
            rest: node.children(),
            edits: Vec::new(),
        }
    }

    fn replace(&mut self, replacement: Element) {
        self.edits.push((
            self.node.children().len() - self.rest.len() - 1,
            replacement,
        ));
    }

    fn finish(self) -> GreenNode {
        if self.edits.is_empty() {
            return self.node.to_owned();
        }
        let mut edits = self.edits.into_iter().peekable();
        GreenNode::new(
            self.node.kind(),
            self.node.children().enumerate().map(|(i, child)| {
                edits
                    .next_if(|(j, _)| *j == i)
                    .map_or_else(|| child.to_owned(), |(_, v)| v)
            }),
        )
    }
}
