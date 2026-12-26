//! A single fresh declaration in a flat group of lexical functions.
//! Remap the lexical graph and final inference keys. Role evidence and
//! executable objects keep their own checks.
use super::{
    Arc, Candidates, Change, Component, Definition, Inputs, K, Rc, Scheme, Snapshot, same_tree,
    spellings,
};
use rowan::{GreenNodeData, GreenTokenData, Language, NodeOrToken};
use yu_syntax::YulangLanguage;

#[derive(Clone, Copy)]
pub(super) struct Insertion {
    // Dense index in the function group, not the position among statements.
    pub(super) at: usize,
}

impl Insertion {
    pub(super) fn between(
        old: &Snapshot,
        new: &Snapshot,
        change: Option<&Change>,
        group: &[Rc<Definition>],
    ) -> Option<Self> {
        if old.entries.is_empty() || new.environment.len() != old.environment.len() + 1 {
            return None;
        }
        if let Some(Change::Declaration { removed, fresh, .. }) = change {
            if !fresh {
                return None;
            }
            // The splice retained every old child. Each statement before
            // it has one optional trailing LF. linked_headers built this
            // function-only group in file order; expressions have no rows.
            // A REPL separator before the new binding has no row either.
            let position = removed.start.div_ceil(2);
            let at = group.partition_point(|f| f.position.unwrap() < position);
            return (at < group.len()).then_some(Self { at });
        }
        let before = old.surface.as_ref()?.1.root.green();
        let after = new.surface.as_ref()?.1.root.green();
        let mut right = after.children();
        let extra = right.len().checked_sub(before.children().len())?;
        if extra == 0 {
            return None;
        }
        let mut at = 0;
        let mut gap = None;
        for left in before.children() {
            let matches = |candidate| match (left, candidate) {
                (NodeOrToken::Node(a), NodeOrToken::Node(b)) => same_tree(a, b),
                (NodeOrToken::Token(a), NodeOrToken::Token(b)) => a == b,
                _ => false,
            };
            if matches(right.clone().next()?) {
                right.next();
            } else {
                if gap.is_some() {
                    return None;
                }
                gap = Some((at, added_name(right.by_ref().take(extra), false)?));
                if !matches(right.next()?) {
                    return None;
                }
            }
            if left
                .into_node()
                .is_some_and(|n| n.kind() == K::BindingStatement.into())
            {
                at += 1;
            }
        }
        let (at, name) = match gap {
            Some(pair) if right.len() == 0 => pair,
            None => (at, added_name(right, true)?),
            _ => return None,
        };
        if !lexical(&before, Some(name.text())) {
            return None;
        }
        Some(Self { at })
    }

    // No old read can target the new name. Relative order is unchanged,
    // so both endpoints move through the same monotone injection. Resolve
    // the new row in its own scope, including self and forward references.
    pub(super) fn reindex(
        self,
        old: &[Candidates],
        resolve: impl FnOnce(usize) -> Candidates,
        copied: &mut usize,
    ) -> Vec<Candidates> {
        let mut next = Vec::with_capacity(old.len() + 1);
        let mut shift = |row: &Candidates| {
            *copied += row.len();
            row.iter().map(|&j| self.shift(j)).collect::<Candidates>()
        };
        let (left, right) = old.split_at(self.at);
        next.extend(left.iter().map(&mut shift));
        next.push(resolve(self.at));
        next.extend(right.iter().map(shift));
        next
    }

    fn shift(self, i: usize) -> usize {
        i + usize::from(i >= self.at)
    }

    // lookup checked the inverse mapping for every member and dependency,
    // including repeated targets. The old entry is now exclusively ours.
    pub(super) fn relocate(self, inputs: &mut Inputs) {
        for (i, _) in &mut inputs.members {
            *i = self.shift(*i);
        }
        for (i, _) in &mut inputs.dependencies {
            *i = self.shift(*i);
        }
    }

    fn previous(self, i: usize) -> Option<usize> {
        match i.cmp(&self.at) {
            std::cmp::Ordering::Less => Some(i),
            std::cmp::Ordering::Equal => None,
            std::cmp::Ordering::Greater => Some(i - 1),
        }
    }

    // For a verified flat splice, statement i is child 2*i (the other
    // children are LF tokens). Green children have constant-time nth.
    // Compare the exact same inputs as lookup without building an owned
    // key or reopening ancestors. Skip only targets without a scheme.
    pub(super) fn shared_singleton<'a>(
        self,
        old: &'a Snapshot,
        new: &Snapshot,
        group: &[Rc<Definition>],
        i: usize,
        edges: &[usize],
    ) -> Option<(usize, &'a Arc<Scheme>)> {
        let key = self.previous(i)?;
        let hit = old.entries.get(&key)?;
        let ([(member, syntax)], [scheme]) = (&hit.inputs.members[..], &hit.output[..]) else {
            return None;
        };
        let root = new.surface.as_ref()?.1.root.green();
        let item = root.children().nth(2 * group[i].position?)?.into_node()?;
        if *member != key || !std::ptr::eq(item, &**syntax) {
            return None;
        }
        let current = edges
            .iter()
            .filter_map(|&j| Some((j, group[j].inferred.get()?)));
        self.same_dependencies(&hit.inputs, current)
            .then_some((key, scheme))
    }

    fn same_dependencies<'a>(
        self,
        previous: &Inputs,
        mut current: impl Iterator<Item = (usize, &'a Arc<Scheme>)>,
    ) -> bool {
        let mut saved = previous.dependencies.iter();
        current.all(|(target, scheme)| {
            saved.next().is_some_and(|(j, interface)| {
                self.previous(target) == Some(*j) && Arc::ptr_eq(scheme, &interface.0)
            })
        }) && saved.next().is_none()
    }

    pub(super) fn lookup<'a>(
        self,
        old: &'a Snapshot,
        first: usize,
        inputs: &Inputs,
    ) -> Option<(usize, &'a Component)> {
        let key = self.previous(first)?;
        let hit = old.entries.get(&key)?;
        let previous = &hit.inputs;
        // The whole old statement was checked in between(). Verify the
        // exact ordered component and every external scheme as well.
        if inputs.members.len() != previous.members.len()
            || !inputs
                .members
                .iter()
                .zip(&previous.members)
                .all(|((i, a), (j, b))| self.previous(*i) == Some(*j) && same_tree(a, b))
            || !self.same_dependencies(
                previous,
                inputs.dependencies.iter().map(|(i, s)| (*i, &s.0)),
            )
        {
            return None;
        }
        Some((key, hit))
    }
}

pub(super) fn added_name<'a>(
    parts: impl Iterator<Item = NodeOrToken<&'a GreenNodeData, &'a rowan::GreenTokenData>>,
    mut appended: bool,
) -> Option<&'a GreenTokenData> {
    let mut added = None;
    for part in parts {
        match part {
            // A REPL submission appends a unit expression to mark the end
            // of the accepted transcript before adding the next binding.
            NodeOrToken::Node(n) if appended && added.is_none() && unit(n) => {
                appended = false;
            }
            NodeOrToken::Node(n) if added.is_none() && n.kind() == K::BindingStatement.into() => {
                added = Some(n)
            }
            NodeOrToken::Token(t)
                if crate::effect::nominal::syntax::trivia_kind(YulangLanguage::kind_from_raw(
                    t.kind(),
                )) => {}
            _ => return None,
        }
    }
    let statement = added?;
    if !lexical(statement, None) {
        return None;
    }
    let mut part = statement;
    for kind in [K::BindingHeader, K::Pattern, K::IdentifierPattern] {
        part = part.children().find_map(NodeOrToken::into_node)?;
        if part.kind() != kind.into() {
            return None;
        }
    }
    bare_name(part).filter(|name| name.text() != "_")
}

fn unit(node: &GreenNodeData) -> bool {
    if node.kind() != K::OperatorChain.into() || node.text_len() != 2.into() {
        return false;
    }
    let mut children = node.children();
    let Some(NodeOrToken::Node(group)) = children.next() else {
        return false;
    };
    children.next().is_none()
        && group.kind() == K::ParenthesizedExpression.into()
        && spellings(group).eq([(K::LParen, "("), (K::RParen, ")")])
}

fn bare_name(part: &GreenNodeData) -> Option<&GreenTokenData> {
    let mut children = part.children();
    let token = children.next()?.into_token()?;
    (children.next().is_none() && token.kind() == K::Identifier.into() && !token.text().is_empty())
        .then_some(token)
}

// Only direct lexical names, applications, grouping and integer literals.
// A prelude lookup may have had no local edge in the old graph, so reject
// every occurrence of the new name, even in a parameter. Do not infer
// independence of implicit method, operator, pattern or document reads.
fn lexical(root: &GreenNodeData, forbidden: Option<&str>) -> bool {
    lexical_tokens(root, forbidden, |_| true, |_| {})
}

pub(super) fn lexical_tokens(
    root: &GreenNodeData,
    forbidden: Option<&str>,
    accept: impl Fn(&rowan::GreenTokenData) -> bool,
    mut identifier: impl FnMut(&GreenTokenData),
) -> bool {
    // Keep only siblings still to be visited. A chain of last children
    // needs no stack entries, even for deeply nested applications.
    let mut stack = smallvec::SmallVec::<[_; 12]>::new();
    let mut parts = root.children();
    loop {
        match parts.next() {
            None => match stack.pop() {
                Some(rest) => parts = rest,
                None => return true,
            },
            Some(NodeOrToken::Token(t)) => {
                if Some(t.text()) == forbidden
                    || t.kind() == K::SigilIdentifier.into()
                    || !accept(t)
                {
                    return false;
                }
            }
            Some(NodeOrToken::Node(n)) => {
                let kind = YulangLanguage::kind_from_raw(n.kind());
                if matches!(kind, K::IdentifierPattern | K::IdentifierExpression) {
                    let Some(word) = bare_name(n).filter(|word| Some(word.text()) != forbidden)
                    else {
                        return false;
                    };
                    identifier(word);
                    continue;
                }
                if !matches!(
                    kind,
                    K::BindingStatement
                        | K::BindingHeader
                        | K::BindingBody
                        | K::Pattern
                        | K::PatternMlApplicationTail
                        | K::PatternCallTail
                        | K::OperatorChain
                        | K::MlArgument
                        | K::IntegerLiteral
                        | K::ParenthesizedExpression
                        | K::CallTail
                        | K::ColonApplicationTail
                ) {
                    return false;
                }
                if parts.len() != 0 {
                    stack.push(parts);
                }
                parts = n.children();
            }
        }
    }
}
