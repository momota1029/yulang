//! §9. Share recognition and capture layout between an open declaration
//! and its specializations. The VM uses one fixed set of string slots.
use super::*;
use crate::recursive::branch::recognizer::{Atom, Item, Repeat, Rule};
use std::collections::HashSet;

type Part = (Atom, Option<String>, Repeat);

impl Driver<'_> {
    pub(super) fn load_parse(&mut self) -> Check<()> {
        let module = self.lib.bundled(super::super::prelude::Module::Parse)?;
        let mut items = module.children();
        let act = items
            .next()
            .filter(|n| n.kind() == K::ActDeclaration)
            .ok_or_else(|| unsupported(&module))?;
        self.effects
            .catalog
            .declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        self.effects
            .catalog
            .publish_imports(&module, "std::text::parse");
        self.link_companions()?;
        self.load_functions(items, "std::text::parse", &self.lib.schemes().parse)
    }

    pub(super) fn rule(&self, env: &Env, node: &Node) -> Check<Arc<Rule>> {
        self.resolve_rule(node, &|name, site| self.lookup_value(env, name, site))
    }

    pub(super) fn resolve_rule(
        &self,
        node: &Node,
        lookup: &impl Fn(&str, &Node) -> Check<Option<Data>>,
    ) -> Check<Arc<Rule>> {
        let mut paths = Vec::new();
        match node.kind() {
            K::StringLiteral => paths.push(vec![token(node)?]),
            K::RuleLiteral => {
                let mut parts = Vec::new();
                for t in node.children_with_tokens() {
                    match t.kind() {
                        K::RuleLiteralStart
                        | K::RuleLiteralEnd
                        | K::Whitespace
                        | K::Newline
                        | K::LineComment
                        | K::BlockComment => (),
                        K::RuleLiteralText => {
                            parts.push((Atom::Token(t.to_string().into()), None, Repeat::One))
                        }
                        K::RuleLazyCapture => {
                            let capture = t.into_node().ok_or_else(|| unsupported(node))?;
                            let name = tokens(&capture)
                                .find(|x| x.kind() == K::RuleLiteralText)
                                .ok_or_else(|| unsupported(&capture))?;
                            if matches!(parts.last(), Some((Atom::Word, _, _))) {
                                return Err(unsupported(&capture));
                            }
                            parts.push((Atom::Word, Some(name.text().to_owned()), Repeat::One));
                        }
                        K::RuleLiteralInterpolation => {
                            let block = t.into_node().ok_or_else(|| unsupported(node))?;
                            let item = one(&one(&block, K::RuleSequence)?, K::RuleItem)?;
                            parts.push(self.rule_item(lookup, &item)?);
                        }
                        _ => return Err(unsupported(node)),
                    }
                }
                paths.push(parts);
            }
            K::RuleExpression => {
                let branches = one(&one(node, K::RuleBody)?, K::RuleAlternation)?;
                for seq in branches.children() {
                    if seq.kind() != K::RuleSequence {
                        return Err(unsupported(&seq));
                    }
                    paths.push(
                        seq.children()
                            .map(|x| self.rule_item(lookup, &x))
                            .collect::<Check<_>>()?,
                    );
                }
            }
            _ => return Err(unsupported(node)),
        }
        layout(paths, node).map(Arc::new)
    }

    fn rule_item(
        &self,
        lookup: &impl Fn(&str, &Node) -> Check<Option<Data>>,
        node: &Node,
    ) -> Check<Part> {
        if node.kind() != K::RuleItem {
            return Err(unsupported(node));
        }
        let mut parts = node.children().peekable();
        if let Some(capture) = parts.next_if(|n| n.kind() == K::RuleCapture) {
            let inner = one(&capture, K::RuleItem)?;
            let (atom, save, repeat) = self.rule_item(lookup, &inner)?;
            // A repeated capture has list or option shape, and a nested
            // parser may return a record. Neither is a string slot.
            if save.is_some()
                || repeat != Repeat::One
                || !matches!(atom, Atom::Word | Atom::Rest)
                || parts.next().is_some()
            {
                return Err(unsupported(node));
            }
            return Ok((atom, Some(identifier(node)?), repeat));
        }
        let atom = if let Some(n) = parts.next_if(|n| n.kind() == K::StringLiteral) {
            token(&n)?.0
        } else {
            let name = tokens(node).next().ok_or_else(|| unsupported(node))?;
            match name.text() {
                ".." => Atom::Rest,
                key => match lookup(key, node)? {
                    Some(Data::Parser(p)) => Atom::Rule(p),
                    Some(Data::Function(f)) if matches!(self.bundled.qualified("std::text::parse","word"),Some(Data::Function(word)) if Rc::ptr_eq(word,&f)) => {
                        Atom::Word
                    }
                    Some(_) => return Err(mismatch(node)),
                    None if key == "word" => Atom::Word,
                    None => return Err(error(node, Cause::Unknown(key.into()))),
                },
            }
        };
        let repeat = if let Some(q) = parts.next_if(|n| n.kind() == K::RuleQuantifier) {
            match tokens(&q).next().as_ref().map(|t| t.text()) {
                Some("*") => Repeat::Many,
                Some("+") => Repeat::Some,
                Some("?") => Repeat::Optional,
                _ => return Err(unsupported(&q)),
            }
        } else {
            Repeat::One
        };
        if let Some(extra) = parts.next() {
            return Err(unsupported(&extra));
        }
        Ok((atom, None, repeat))
    }

    // Allocate the output types in the scalar graph. Match writes the
    // result and captures directly, before the guard or body runs.
    pub(super) fn recognize(
        &mut self,
        input: usize,
        rule: Arc<Rule>,
    ) -> (Data, Vec<(String, Data)>) {
        let mut captures = Vec::new();
        let result = self.cells.len();
        self.cells.push(Expr::Literal(Value::Bit(false)));
        self.publish.push(Event::Private);
        for name in &rule.names {
            self.cells.push(Expr::Literal(Value::Text("".into())));
            self.publish.push(Event::Private);
            // An enclosing disjunction may merge bindings before
            // checking the combined gate. A miss wrote no captures.
            let value = Expr::Branch(
                Box::new(Expr::Read(result + 1)),
                Box::new(Expr::Read(self.cells.len())),
                Box::new(Expr::Literal(Value::Text("".into()))),
            );
            captures.push((name.clone(), Data::Scalar(Base::Str, value)));
        }
        self.steps.push(Step::Match {
            input,
            result,
            rule,
        });
        (Data::Scalar(Base::Bool, Expr::Read(result + 1)), captures)
    }
}

fn token(node: &Node) -> Check<Part> {
    let text = super::super::plain_string(node).map_err(|n| unsupported(&n))?;
    Ok((Atom::Token(text), None, Repeat::One))
}

fn layout(paths: Vec<Vec<Part>>, site: &Node) -> Check<Rule> {
    let mut names = Vec::new();
    let mut keys = HashMap::new();
    let mut alternatives = Vec::new();
    for parts in paths {
        let mut seen = HashSet::new();
        let mut seq = Vec::new();
        let n = parts.len();
        for (i, (atom, name, repeat)) in parts.into_iter().enumerate() {
            if matches!(atom, Atom::Rest) && (i + 1 != n || repeat != Repeat::One) {
                return Err(unsupported(site));
            }
            let save = if let Some(name) = name {
                let id = if let Some(&id) = keys.get(&name) {
                    id
                } else if alternatives.is_empty() {
                    let id = names.len();
                    names.push(name.clone());
                    keys.insert(name.clone(), id);
                    id
                } else {
                    return Err(unsupported(site));
                };
                if !seen.insert(id) {
                    return Err(error(site, Cause::Duplicate(name)));
                }
                Some(id)
            } else {
                None
            };
            seq.push(Item { atom, save, repeat });
        }
        if seen.len() != names.len() {
            return Err(unsupported(site));
        }
        alternatives.push(seq);
    }
    if alternatives.is_empty() {
        return Err(unsupported(site));
    }
    Ok(Rule {
        names,
        alternatives,
    })
}
