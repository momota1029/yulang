//! §9. Share recognition and capture layout between an open declaration
//! and its specializations. Pure string recognition has fixed VM slots.
//! General parsers return a value through the ordinary parse handler.
use super::*;
use crate::recursive::branch::recognizer::{Atom, Item, Repeat, Rule};
use std::collections::HashSet;

pub(super) type Part = (Piece, Option<String>, Repeat);

pub(super) enum Piece {
    Primitive(Atom),
    Call(String, Node),
    Group(Sequence<Part>),
}

pub(super) enum Plan {
    Static(Arc<Rule>),
    Action(Sequence<Part>),
}

#[derive(Clone)]
pub(super) struct Sequence<T> {
    pub items: Vec<T>,
    output: Output,
}

pub(super) type Action = Sequence<(Option<String>, Data)>;

#[derive(Clone, Copy)]
enum Output {
    Unit,
    Single(usize),
    Record,
}

pub(super) enum Captures<T> {
    Unit,
    Single(T),
    Record(Vec<(String, T)>),
}

impl Output {
    // The same slots select graph ports during inference and actual
    // return values during execution. Only named slots become fields.
    fn collect<T>(self, mut slots: Vec<(Option<String>, T)>) -> Captures<T> {
        match self {
            Self::Unit => Captures::Unit,
            Self::Single(index) => Captures::Single(slots.swap_remove(index).1),
            Self::Record => Captures::Record(
                slots
                    .into_iter()
                    .filter_map(|(key, value)| Some((key?, value)))
                    .collect(),
            ),
        }
    }
}

mod action;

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
        let mut items = items.peekable();
        while let Some(decl) =
            items.next_if(|n| matches!(n.kind(), K::StructDeclaration | K::TypeDeclaration))
        {
            self.declare(&decl)?;
            if decl.kind() == K::TypeDeclaration {
                self.bundled
                    .private_layout(identifier(&decl)?, module.clone());
            }
        }
        self.specialize_parser(items.peek().ok_or_else(|| unsupported(&module))?)?;
        // An opaque receiver exposes only the schemes checked in its
        // defining module. Solve its methods before importing clients.
        let mut methods = self
            .methods
            .values()
            .filter(|f| f.body.ancestors().last().as_ref() == Some(&module))
            .cloned()
            .collect::<Vec<_>>();
        methods.sort_by_key(|f| f.body.text_range().start());
        self.infer_library(&methods, None)?;
        self.load_functions(items, "std::text::parse", &self.lib.schemes().parse)
    }

    pub(super) fn rule(&mut self, env: &Env, node: &Node) -> Check<Data> {
        match self.resolve_rule(node, &|name, site| self.lookup_value(env, name, site))? {
            Plan::Static(rule) => Ok(Data::Parser(rule)),
            Plan::Action(parts) => self.parser_action(env, parts, node),
        }
    }

    pub(super) fn resolve_rule(
        &self,
        node: &Node,
        lookup: &impl Fn(&str, &Node) -> Check<Option<Data>>,
    ) -> Check<Plan> {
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
                        K::RuleLiteralText => parts.push((
                            Piece::Primitive(Atom::Token(t.to_string().into())),
                            None,
                            Repeat::One,
                        )),
                        K::RuleLazyCapture => {
                            let capture = t.into_node().ok_or_else(|| unsupported(node))?;
                            let name = tokens(&capture)
                                .find(|x| x.kind() == K::RuleLiteralText)
                                .ok_or_else(|| unsupported(&capture))?;
                            if matches!(parts.last(), Some((Piece::Primitive(Atom::Word), _, _))) {
                                return Err(unsupported(&capture));
                            }
                            parts.push((
                                Piece::Primitive(Atom::Word),
                                Some(name.text().to_owned()),
                                Repeat::One,
                            ));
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
        if paths
            .iter()
            .flatten()
            .any(|(piece, _, _)| !matches!(piece, Piece::Primitive(_)))
        {
            let [parts] = paths.try_into().map_err(|_: Vec<_>| unsupported(node))?;
            let sequence = Sequence::new(parts, node, node.kind() == K::RuleLiteral)?;
            return Ok(Plan::Action(sequence));
        }
        layout(paths, node).map(Arc::new).map(Plan::Static)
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
            // Repeated captures and embedded string recognizers still
            // need their own list, option or record layouts.
            if save.is_some()
                || repeat != Repeat::One
                || matches!(atom, Piece::Primitive(Atom::Rule(_) | Atom::Token(_)))
                || parts.next().is_some()
            {
                return Err(unsupported(node));
            }
            return Ok((atom, Some(identifier(node)?), repeat));
        }
        let atom = if let Some(n) = parts.next_if(|n| n.kind() == K::StringLiteral) {
            token(&n)?.0
        } else if let Some(group) = parts.next_if(|n| n.kind() == K::RuleAlternation) {
            let sequence = one(&group, K::RuleSequence)?;
            let items = sequence
                .children()
                .map(|item| self.rule_item(lookup, &item))
                .collect::<Check<_>>()?;
            Piece::Group(Sequence::new(items, node, false)?)
        } else {
            let name = tokens(node).next().ok_or_else(|| unsupported(node))?;
            match name.text() {
                ".." => Piece::Primitive(Atom::Rest),
                key => match lookup(key, node)? {
                    Some(Data::Parser(p)) => Piece::Primitive(Atom::Rule(p)),
                    Some(Data::Function(f)) if matches!(self.bundled.qualified("std::text::parse","word"),Some(Data::Function(word)) if Rc::ptr_eq(word,&f)) => {
                        Piece::Primitive(Atom::Word)
                    }
                    Some(value) if value.callable() => Piece::Call(key.to_owned(), node.clone()),
                    Some(_) => return Err(mismatch(node)),
                    None if key == "word" => Piece::Primitive(Atom::Word),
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
    Ok((Piece::Primitive(Atom::Token(text)), None, Repeat::One))
}

impl Sequence<Part> {
    // Y2 lower_rule_sequence. A group can return a single value, ()
    // or a record of named captures. Short interpolation discards
    // unnamed results (§9.2).
    fn new(items: Vec<Part>, site: &Node, discard: bool) -> Check<Self> {
        let mut names = HashSet::new();
        let mut output = Output::Unit;
        for (i, (piece, name, repeat)) in items.iter().enumerate() {
            if *repeat != Repeat::One
                || matches!(piece, Piece::Primitive(Atom::Rest)) && i + 1 != items.len()
            {
                return Err(unsupported(site));
            }
            if let Some(name) = name {
                if !names.insert(name) {
                    return Err(error(site, Cause::Duplicate(name.clone())));
                }
                if matches!(output, Output::Single(_)) {
                    return Err(unsupported(site));
                }
                output = Output::Record;
            } else if !discard
                && !matches!(
                    piece,
                    Piece::Primitive(Atom::Token(_) | Atom::Rest)
                        | Piece::Group(Sequence {
                            output: Output::Unit,
                            ..
                        })
                )
            {
                if !matches!(output, Output::Unit) {
                    return Err(unsupported(site));
                }
                output = Output::Single(i);
            }
        }
        Ok(Self { items, output })
    }

    pub(super) fn lower<T>(
        self,
        mut lower: impl FnMut(Piece) -> Check<T>,
    ) -> Check<Sequence<(Option<String>, T)>> {
        let mut items = Vec::new();
        for (piece, name, _) in self.items {
            items.push((name, lower(piece)?));
        }
        Ok(Sequence {
            items,
            output: self.output,
        })
    }
}

impl<T> Sequence<(Option<String>, T)> {
    pub(super) fn captures(self) -> Captures<T> {
        self.output.collect(self.items)
    }
}

fn layout(paths: Vec<Vec<Part>>, site: &Node) -> Check<Rule> {
    let mut names = Vec::new();
    let mut keys = HashMap::new();
    let mut alternatives = Vec::new();
    for parts in paths {
        let mut seen = HashSet::new();
        let mut seq = Vec::new();
        let n = parts.len();
        for (i, (piece, name, repeat)) in parts.into_iter().enumerate() {
            let Piece::Primitive(atom) = piece else {
                return Err(unsupported(site));
            };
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
