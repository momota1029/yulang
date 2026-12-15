//! Shared by standard-library code generation and ordinary functions.
//! Compute result dependencies from every arm, and keep only the first
//! matching action per tag. See Fresh.Effect.Branch.CaseTable.
use std::{collections::HashMap, ops::Range};
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node};

pub(super) struct Plan<M> {
    pub owner: usize,
    pub params: Vec<bool>,
    pub args: Vec<bool>,
    pub fixed: Kinds,
    pub unreachable: Vec<Range<usize>>,
    table: Vec<Option<Action<M>>>,
}

pub(super) enum Action<M> {
    Payload,
    Arg(usize),
    Int(u64),
    Bit(bool),
    Abort(M),
}

#[derive(Clone, Copy, Default)]
pub(super) struct Kinds {
    pub int: bool,
    pub bit: bool,
}

pub(super) enum Fault {
    Unsupported,
    WrongEnum,
    Arity,
    Missing(usize, usize),
}

/// Each frontend supplies its own name environment and abort operand.
/// The tag indices refer to the layout returned by this same context.
pub(super) trait Context {
    type Error;
    type Message;

    fn fail(&self, node: &Node, fault: Fault) -> Self::Error;
    fn resolve(&self, head: &Node, path: Option<&Node>) -> Result<(usize, usize), Self::Error>;
    fn layout(&self, owner: usize) -> (usize, &[Option<usize>]);
    fn binder(&self, tail: &Node) -> Result<Option<String>, Self::Error>;
    fn abort(
        &self,
        rhs: &Node,
        binder: Option<&str>,
        args: &HashMap<String, usize>,
    ) -> Result<Self::Message, Self::Error>;
}

impl<M> Plan<M> {
    pub fn action(&self, tag: usize) -> &Action<M> {
        self.table[tag].as_ref().expect("exhaustive case")
    }

    fn new(owner: usize, arity: usize, tags: usize, extra: usize) -> Self {
        Self {
            owner,
            params: vec![false; arity],
            args: vec![false; extra],
            fixed: Kinds::default(),
            unreachable: Vec::new(),
            table: (0..tags).map(|_| None).collect(),
        }
    }
}

pub(super) struct Pattern {
    pub owner: usize,
    pub tag: usize,
    pub field: Option<usize>,
    pub binder: Option<String>,
    pub rhs: Node,
}

pub(super) fn pattern<C: Context>(
    cx: &C,
    arm: &Node,
    expected: Option<usize>,
) -> Result<Pattern, C::Error> {
    let mut pair = arm.children();
    let (Some(pat), Some(rhs), None) = (pair.next(), pair.next(), pair.next()) else {
        return Err(cx.fail(arm, Fault::Unsupported));
    };
    if arm.kind() != K::CaseArm || pat.kind() != K::Pattern || rhs.kind() != K::OperatorChain {
        return Err(cx.fail(arm, Fault::Unsupported));
    }
    constructor(cx, &pat, rhs, expected)
}

// The fixed table only accepts an unguarded body. Ordered dispatch
// resolves the same constructor after separating the guard.
pub(super) fn constructor<C: Context>(
    cx: &C,
    pat: &Node,
    rhs: Node,
    expected: Option<usize>,
) -> Result<Pattern, C::Error> {
    let mut parts = pat.children().peekable();
    let head = parts
        .next()
        .filter(|n| n.kind() == K::IdentifierPattern)
        .ok_or_else(|| cx.fail(pat, Fault::Unsupported))?;
    let path = parts.next_if(|n| n.kind() == K::PatternPathTail);
    let key = cx.resolve(&head, path.as_ref())?;
    resolved_constructor(cx, pat, rhs, expected, key, parts)
}

pub(super) fn resolved_constructor<C: Context>(
    cx: &C,
    pat: &Node,
    rhs: Node,
    expected: Option<usize>,
    (owner, tag): (usize, usize),
    mut parts: impl Iterator<Item = Node>,
) -> Result<Pattern, C::Error> {
    if expected.is_some_and(|i| i != owner) {
        return Err(cx.fail(pat, Fault::WrongEnum));
    }
    let field = cx.layout(owner).1[tag];
    let tail = parts.next();
    if tail.is_some() != field.is_some() || parts.next().is_some() {
        return Err(cx.fail(pat, Fault::Arity));
    }
    let binder = tail.as_ref().map(|n| cx.binder(n)).transpose()?.flatten();
    Ok(Pattern {
        owner,
        tag,
        field,
        binder,
        rhs,
    })
}

pub(super) fn lower<C: Context>(
    cx: &C,
    block: &Node,
    args: &HashMap<String, usize>,
) -> Result<Plan<C::Message>, C::Error> {
    let mut plan = None;
    for arm in block.children().filter(|n| n.kind() != K::CaseArmSeparator) {
        let Pattern {
            owner,
            tag,
            field,
            binder,
            rhs,
        } = pattern(cx, &arm, plan.as_ref().map(|p: &Plan<_>| p.owner))?;
        let t = plan.get_or_insert_with(|| {
            let (arity, layout) = cx.layout(owner);
            Plan::new(owner, arity, layout.len(), args.len())
        });
        let action = body(cx, &rhs, binder.as_deref(), args)?;
        match action {
            Action::Payload => t.params[field.expect("payload binder")] = true,
            Action::Arg(i) => t.args[i] = true,
            Action::Int(_) => t.fixed.int = true,
            Action::Bit(_) => t.fixed.bit = true,
            Action::Abort(_) => {}
        }
        if t.table[tag].is_some() {
            let r = arm.text_range();
            t.unreachable
                .push(usize::from(r.start())..usize::from(r.end()));
        } else {
            t.table[tag] = Some(action);
        }
    }
    let t = plan.ok_or_else(|| cx.fail(block, Fault::Unsupported))?;
    if let Some(tag) = t.table.iter().position(Option::is_none) {
        return Err(cx.fail(block, Fault::Missing(t.owner, tag)));
    }
    Ok(t)
}

fn body<C: Context>(
    cx: &C,
    rhs: &Node,
    binder: Option<&str>,
    args: &HashMap<String, usize>,
) -> Result<Action<C::Message>, C::Error> {
    let mut parts = rhs.children();
    let Some(head) = parts.next() else {
        return Err(cx.fail(rhs, Fault::Unsupported));
    };
    if parts.next().is_some() {
        return cx.abort(rhs, binder, args).map(Action::Abort);
    }
    let token = head
        .children_with_tokens()
        .filter_map(|t| t.into_token())
        .find(|t| matches!(t.kind(), K::Identifier | K::Integer))
        .ok_or_else(|| cx.fail(&head, Fault::Unsupported))?;
    let text = token.text();
    match head.kind() {
        K::IntegerLiteral => text
            .parse()
            .map(Action::Int)
            .map_err(|_| cx.fail(&head, Fault::Unsupported)),
        K::IdentifierExpression => match text {
            "true" => Ok(Action::Bit(true)),
            "false" => Ok(Action::Bit(false)),
            x if Some(x) == binder => Ok(Action::Payload),
            x => args
                .get(x)
                .copied()
                .map(Action::Arg)
                .ok_or_else(|| cx.fail(&head, Fault::Unsupported)),
        },
        _ => Err(cx.fail(&head, Fault::Unsupported)),
    }
}
