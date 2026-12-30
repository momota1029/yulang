//! §9. Share recognition and capture layout between an open declaration
//! and its specializations. Pure string recognition has fixed VM slots.
//! General parsers return a value through the ordinary parse handler.
use super::*;
use crate::recursive::branch::recognizer::{Atom, Item, Mode, Repeat, Rule};
use std::collections::HashSet;

pub(super) type Part = (Piece, Option<String>, Repeat);

pub(super) enum Piece {
    Primitive(Atom),
    Call(String, Node, Option<Arc<Rule>>),
    Group(Choices),
}

pub(super) enum Plan {
    Static(Arc<Rule>),
    Action(Choices),
}

#[derive(Clone)]
pub(super) struct Sequence<T> {
    pub items: Vec<T>,
    output: Output,
}

pub(super) use action::Action;
pub(super) type Choices = Vec<Sequence<Part>>;

#[derive(Clone)]
enum Output {
    Unit,
    Single(usize),
    Tuple(Vec<usize>),
    Record,
}

pub(super) enum Captures<T> {
    Unit,
    Single(T),
    Tuple(Vec<T>),
    Record(Vec<(String, T)>),
}

impl Output {
    // The same slots select graph ports during inference and actual
    // return values during execution. Only named slots become fields.
    fn collect<T>(self, mut slots: Vec<(Option<String>, T)>) -> Captures<T> {
        match self {
            Self::Unit => Captures::Unit,
            Self::Single(index) => Captures::Single(slots.swap_remove(index).1),
            Self::Tuple(indices) => {
                let mut positions = indices.into_iter().peekable();
                Captures::Tuple(
                    slots
                        .into_iter()
                        .enumerate()
                        .filter_map(|(i, (_, v))| positions.next_if_eq(&i).map(|_| v))
                        .collect(),
                )
            }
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
    pub(super) fn load_parse(&mut self, open: bool) -> Check<()> {
        const PATH: &str = "std::text::parse";
        self.load_library(text::STRINGS)?;
        let module = self.lib.bundled(super::super::prelude::Module::Parse)?;
        let mut items = module.children();
        let act = items
            .next()
            .filter(|n| n.kind() == K::ActDeclaration)
            .ok_or_else(|| unsupported(&module))?;
        self.effects
            .catalog
            .declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        if open {
            self.effects.catalog.publish_imports(&module, PATH);
        } else {
            self.effects.catalog.private_imports(&module, PATH);
        }
        self.link_companions()?;
        let mut items = items.peekable();
        while let Some(decl) =
            items.next_if(|n| matches!(n.kind(), K::StructDeclaration | K::TypeDeclaration))
        {
            if !open {
                self.bundled_structure(
                    PATH,
                    &module,
                    &decl,
                    tokens(&decl).any(|t| t.kind() == K::PubKw),
                )?;
                continue;
            }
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
        // The private repetition helpers use range loops even when
        // there are no loops in the importing source.
        if self.loops.is_none() {
            self.load_flow()?;
        }
        let schemes = self.lib.schemes();
        let cache = if open {
            &schemes.parse
        } else {
            &schemes.parse_private
        };
        self.load_functions(items, PATH, cache, open)
    }

    pub(super) fn parse_scope(&self, site: &Node) -> Check<&Node> {
        self.bundled
            .loaded
            .get("std::text::parse")
            .ok_or_else(|| unsupported(site))
    }

    pub(super) fn rule(&mut self, env: &Env, node: &Node) -> Check<Data> {
        match self.resolve_rule(node, &|name, site| {
            self.parser_reference(name, site, self.lookup_value(env, name, site)?)
        })? {
            Plan::Static(rule) => Ok(Data::Parser(rule)),
            Plan::Action(parts) => self.parser_action(env, parts, node),
        }
    }

    pub(super) fn parser_reference(
        &self,
        key: &str,
        node: &Node,
        value: Option<Data>,
    ) -> Check<Piece> {
        match value {
            Some(Data::Parser(p)) => Ok(Piece::Primitive(Atom::Rule(p))),
            Some(Data::Function(f)) if matches!(self.bundled.qualified("std::text::parse","word"),Some(Data::Function(word)) if Rc::ptr_eq(word,&f)) => {
                Ok(Piece::Primitive(Atom::Word))
            }
            Some(Data::Callback(f)) => Ok(Piece::Call(
                key.to_owned(),
                node.clone(),
                f.pure_recognizer(),
            )),
            Some(value) if value.callable() => Ok(Piece::Call(key.to_owned(), node.clone(), None)),
            Some(_) => Err(mismatch(node)),
            None if key == "word" => Ok(Piece::Primitive(Atom::Word)),
            None => Err(error(node, Cause::Unknown(key.into()))),
        }
    }

    pub(super) fn resolve_rule(
        &self,
        node: &Node,
        lookup: &impl Fn(&str, &Node) -> Check<Piece>,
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
                            for item in one(&block, K::RuleSequence)?.children() {
                                parts.push(self.rule_item(lookup, &item)?);
                            }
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
        // A pattern only observes named captures. For a parser value
        // a long sequence with no names also returns positional values.
        let positional = node.kind() == K::RuleExpression
            && !node.parent().is_some_and(|p| p.kind() == K::Pattern);
        let actions = paths.iter().any(|parts| {
            let keep = positional && parts.iter().all(|(_, name, _)| name.is_none());
            parts.iter().any(|(piece, name, repeat)| match piece {
                Piece::Primitive(Atom::Word) => *repeat != Repeat::One && (name.is_some() || keep),
                Piece::Group(_) => true,
                Piece::Call(_, _, pure) => pure.is_none() || name.is_some() || keep,
                Piece::Primitive(Atom::Rule(_)) => name.is_some() || keep,
                Piece::Primitive(Atom::Token(_)) => name.is_some(),
                _ => false,
            })
        });
        if actions {
            return Ok(Plan::Action(choices(paths, node, !positional)?));
        }
        layout(paths, node, positional)
            .map(Arc::new)
            .map(Plan::Static)
    }

    fn rule_item(&self, lookup: &impl Fn(&str, &Node) -> Check<Piece>, node: &Node) -> Check<Part> {
        if node.kind() != K::RuleItem {
            return Err(unsupported(node));
        }
        let mut parts = node.children().peekable();
        if let Some(capture) = parts.next_if(|n| n.kind() == K::RuleCapture) {
            let inner = one(&capture, K::RuleItem)?;
            let (atom, save, repeat) = self.rule_item(lookup, &inner)?;
            if save.is_some() || parts.next().is_some() {
                return Err(unsupported(node));
            }
            return Ok((atom, Some(identifier(node)?), repeat));
        }
        let atom = if let Some(n) = parts.next_if(|n| n.kind() == K::StringLiteral) {
            token(&n)?.0
        } else if let Some(group) = parts.next_if(|n| n.kind() == K::RuleAlternation) {
            let mut paths = Vec::new();
            for seq in group.children() {
                if seq.kind() != K::RuleSequence {
                    return Err(unsupported(&seq));
                }
                paths.push(
                    seq.children()
                        .map(|item| self.rule_item(lookup, &item))
                        .collect::<Check<_>>()?,
                );
            }
            Piece::Group(choices(paths, node, false)?)
        } else {
            let name = tokens(node).next().ok_or_else(|| unsupported(node))?;
            match name.text() {
                ".." => Piece::Primitive(Atom::Rest),
                key => lookup(key, node)?,
            }
        };
        let repeat = if let Some(q) = parts.next_if(|n| n.kind() == K::RuleQuantifier) {
            match tokens(&q).next().as_ref().map(|t| t.text()) {
                Some("*") => Repeat::Many,
                Some("+") => Repeat::Some,
                Some("?") => Repeat::Optional,
                Some("*?") => Repeat::LazyMany,
                Some("+?") => Repeat::LazySome,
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

    // Both interpretations use the same checked capture slots. Only
    // parser values ask for unnamed results and the parse cursor.
    fn recognition(&mut self, input: usize, rule: Arc<Rule>, mode: Mode) -> (Data, Vec<Data>) {
        let result = self.cells.len();
        let mut allocate = |value| {
            self.cells.push(Expr::Literal(value));
            self.publish.push(Event::Private);
            Expr::Read(self.cells.len())
        };
        let hit = allocate(Value::Bit(false));
        let mut captures = Vec::new();
        for _ in 0..rule.width(mode) {
            let field = allocate(Value::Text("".into()));
            // A disjunction may merge bindings before its combined
            // gate is checked. A failing alternative writes no values.
            let value = Expr::Branch(
                Box::new(hit.clone()),
                Box::new(field),
                Box::new(Expr::Literal(Value::Text("".into()))),
            );
            captures.push(Data::Scalar(Base::Str, value));
        }
        if mode == Mode::Prefix {
            allocate(Value::Num(0.into()));
            allocate(Value::Text("".into()));
        }
        self.steps.push(Step::Match {
            input,
            result,
            rule,
            mode,
        });
        (Data::Scalar(Base::Bool, hit), captures)
    }

    pub(super) fn recognize(
        &mut self,
        input: usize,
        rule: Arc<Rule>,
    ) -> (Data, Vec<(String, Data)>) {
        let (hit, values) = self.recognition(input, rule.clone(), Mode::Whole);
        (hit, rule.names.iter().cloned().zip(values).collect())
    }

    // §9.4. Enter through the active parse handler, including a
    // user-supplied parser calling this one at a nonzero position.
    pub(super) fn parse_static(&mut self, env: &Env, rule: Arc<Rule>, site: &Node) -> Check<Data> {
        let op = |name| {
            self.effects
                .catalog
                .operation("std::text::parse::parse", name, self.parse_scope(site)?)?
                .ok_or_else(|| unsupported(site))
        };
        let (source, advance, expected) = (op("source")?, op("advance")?, op("expected")?);
        let text = self
            .perform(env, source, Data::unit(), site)?
            .require(Base::Str, site)?;
        let input = self.slot(text);
        let (hit, values) = self.recognition(input, rule.clone(), Mode::Prefix);
        let count = Data::Scalar(Base::Int, Expr::Read(self.cells.len() - 1));
        let label = Data::Scalar(Base::Str, Expr::Read(self.cells.len()));
        self.perform(env, advance, count, site)?;
        let reject = self.unless(hit, site)?;
        let success = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        self.patch(reject);
        self.perform(env, expected, label, site)?;
        self.patch(success);
        Ok(static_result(&rule, values).data())
    }
}

pub(super) fn static_result<T>(rule: &Rule, mut values: Vec<T>) -> Captures<T> {
    if !rule.names.is_empty() {
        Captures::Record(rule.names.iter().cloned().zip(values).collect())
    } else {
        match values.len() {
            0 => Captures::Unit,
            1 => Captures::Single(values.pop().unwrap()),
            _ => Captures::Tuple(values),
        }
    }
}

impl Captures<Data> {
    fn data(self) -> Data {
        match self {
            Self::Unit => Data::unit(),
            Self::Single(value) => value,
            Self::Tuple(xs) => Data::Tuple(xs.into()),
            Self::Record(fields) => Data::Record(None, Rc::new(fields.into_iter().collect())),
        }
    }
}

fn token(node: &Node) -> Check<Part> {
    let text = super::super::plain_string(node).map_err(|n| unsupported(&n))?;
    Ok((Piece::Primitive(Atom::Token(text)), None, Repeat::One))
}

fn choices(paths: Vec<Vec<Part>>, site: &Node, discard: bool) -> Check<Choices> {
    if paths.is_empty() {
        return Err(unsupported(site));
    }
    let mut keys = None;
    paths
        .into_iter()
        .map(|path| {
            let seq = Sequence::new(path, site, discard)?;
            let mut names: Vec<_> = seq.items.iter().filter_map(|(_, k, _)| k.clone()).collect();
            names.sort();
            if keys.as_ref().is_some_and(|prior| prior != &names) {
                return Err(error(site, Cause::AlternativeBindings));
            }
            keys = Some(names);
            Ok(seq)
        })
        .collect()
}

impl Sequence<Part> {
    // Y2 lower_rule_sequence. A group can return a single value, ()
    // or a record of named captures. Short interpolation discards
    // unnamed results (§9.2).
    fn new(mut items: Vec<Part>, site: &Node, discard: bool) -> Check<Self> {
        let mut names = HashSet::new();
        let mut output = Output::Unit;
        let count = items.len();
        for (i, (piece, name, repeat)) in items.iter_mut().enumerate() {
            if let Piece::Primitive(atom) = piece {
                *repeat = quantifier(atom, *repeat, i + 1 == count, site)?;
            }
            if let Some(name) = name {
                if !names.insert(name.as_str()) {
                    return Err(error(site, Cause::Duplicate(name.clone())));
                }
                output = Output::Record;
            } else if !discard
                && !matches!(piece, Piece::Primitive(Atom::Token(_) | Atom::Rest))
                && !matches!(piece, Piece::Group(group) if group.iter().all(|s| matches!(s.output, Output::Unit)))
            {
                match &mut output {
                    Output::Unit => output = Output::Single(i),
                    Output::Single(j) => output = Output::Tuple(vec![*j, i]),
                    Output::Tuple(values) => values.push(i),
                    Output::Record => {}
                }
            }
        }
        Ok(Self { items, output })
    }

    pub(super) fn lower<T>(
        self,
        mut lower: impl FnMut(Piece, Repeat) -> Check<T>,
    ) -> Check<Sequence<(Option<String>, T)>> {
        let mut items = Vec::new();
        for (piece, name, repeat) in self.items {
            items.push((name, lower(piece, repeat)?));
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

fn quantifier(atom: &Atom, repeat: Repeat, last: bool, site: &Node) -> Check<Repeat> {
    if !matches!(atom, Atom::Rest) {
        return Ok(repeat);
    }
    if repeat != Repeat::One {
        return Err(unsupported(site));
    }
    Ok(if last { Repeat::One } else { Repeat::Span })
}

fn layout(paths: Vec<Vec<Part>>, site: &Node, keep_positional: bool) -> Check<Rule> {
    let mut names = Vec::new();
    let mut keys = HashMap::new();
    let mut alternatives = Vec::new();
    let mut positional = None;
    for parts in paths {
        let keep_values = keep_positional && parts.iter().all(|(_, name, _)| name.is_none());
        let mut count = 0;
        let mut seen = HashSet::new();
        let mut seq = Vec::new();
        let n = parts.len();
        for (i, (piece, name, repeat)) in parts.into_iter().enumerate() {
            let atom = match piece {
                Piece::Primitive(atom) => atom,
                Piece::Call(_, _, Some(pure)) => Atom::Rule(pure),
                _ => return Err(unsupported(site)),
            };
            let repeat = quantifier(&atom, repeat, i + 1 == n, site)?;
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
            } else if keep_values && matches!(atom, Atom::Word) {
                debug_assert!(repeat == Repeat::One);
                count += 1;
                Some(count - 1)
            } else {
                None
            };
            seq.push(Item { atom, save, repeat });
        }
        if seen.len() != names.len() {
            return Err(unsupported(site));
        }
        if positional
            .replace(count)
            .is_some_and(|prior| prior != count)
        {
            return Err(mismatch(site));
        }
        alternatives.push(seq);
    }
    if alternatives.is_empty() {
        return Err(unsupported(site));
    }
    Ok(Rule {
        names,
        positional: positional.unwrap_or_default(),
        alternatives,
    })
}
