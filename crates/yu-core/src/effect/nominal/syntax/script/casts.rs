//! §6.5. A scope sees its own conversions, public ones opened by a
//! star import and those of its parent. A conversion is identified by
//! both fully applied endpoints and its declaration site.
use super::super::{children, modules::Link};
use super::*;
use kinds::{Constructor, Head, Term};
use pattern::Pattern;
mod pattern;
mod search;
pub(super) use search::Step;

#[derive(Clone, Default)]
pub(super) struct Casts {
    roots: HashMap<Node, usize>,
    visible: Vec<Rc<Rules>>,
    // A declaration cannot justify its own implementation.
    checking: Option<Node>,
}

pub(super) struct Rule {
    pub pattern: Pattern,
    pub param: String,
    pub body: Node,
    pub position: Option<usize>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Module(Option<usize>);

#[derive(Default, Clone)]
struct Rules {
    ordered: Vec<Rc<Rule>>,
    sources: HashMap<Constructor, Vec<usize>>,
    wildcard: bool,
    any_target: bool,
    applied: bool,
    names: HashMap<String, Constructor>,
    targets: HashMap<String, Constructor>,
}

impl Rules {
    fn insert(&mut self, header: &Header) {
        let index = self.ordered.len();
        let rule = &header.rule;
        self.applied |=
            !rule.pattern.source.args.is_empty() || !rule.pattern.target.args.is_empty();
        if let Head::Known(c) = rule.pattern.source.head {
            self.sources.entry(c).or_default().push(index);
            self.names.insert(header.from.clone(), c);
        } else {
            self.wildcard = true;
        }
        if let Head::Known(c) = rule.pattern.target.head {
            self.targets.insert(header.to.clone(), c);
            self.names.insert(header.to.clone(), c);
        } else {
            self.any_target = true;
        }
        self.ordered.push(rule.clone());
    }

    // Later layers have priority only at an identical instantiated edge.
    fn starting(&self, source: &Term) -> impl Iterator<Item = usize> {
        let (count, indices) = match source.head {
            Head::Known(c) if !self.wildcard => {
                (0, self.sources.get(&c).map_or(&[][..], Vec::as_slice))
            }
            _ => (self.ordered.len(), &[][..]),
        };
        (0..count).chain(indices.iter().copied()).rev()
    }

    fn overlap(&self, start: usize, header: &Header) -> Option<&Rule> {
        let pattern = &header.rule.pattern;
        self.starting(&pattern.source)
            .take_while(|&i| i >= start)
            .map(|i| self.ordered[i].as_ref())
            .find(|old| old.pattern.overlaps(pattern))
    }

    fn named(&self, name: &str) -> Option<Term> {
        let c = Base::from_name(name)
            .map(Constructor::Scalar)
            .or_else(|| self.names.get(name).copied())?;
        Some(Term::known(c))
    }
}

impl Casts {
    pub fn is_empty(&self) -> bool {
        self.visible.is_empty()
    }

    /// A bundled source has no user scope.
    pub fn module(&self, site: &Node) -> Module {
        Module(if self.roots.is_empty() {
            Some(0)
        } else {
            site.ancestors().find_map(|n| self.roots.get(&n).copied())
        })
    }

    fn rules(&self, module: Module) -> Option<&Rules> {
        self.visible.get(module.0?).map(|rules| &**rules)
    }

    pub fn needs_parameters(&self) -> bool {
        self.visible.iter().any(|r| r.applied)
    }

    pub fn applied(&self, module: Module) -> bool {
        self.rules(module).is_some_and(|rules| rules.applied)
    }

    pub fn starts_at(&self, module: Module, head: Constructor) -> bool {
        self.rules(module)
            .is_some_and(|rules| rules.wildcard || rules.sources.contains_key(&head))
    }

    pub fn accepts_head(&self, module: Module, head: Constructor) -> bool {
        self.rules(module)
            .is_some_and(|rules| rules.any_target || rules.targets.values().any(|&c| c == head))
    }

    pub fn enters(&self, module: Module, to: &str) -> bool {
        self.rules(module)
            .is_some_and(|r| r.any_target || r.targets.contains_key(to))
    }

    pub fn mentions(&self, module: Module, name: &str) -> bool {
        self.rules(module)
            .is_some_and(|r| r.wildcard || r.any_target || r.names.contains_key(name))
    }

    pub fn targets(&self, module: Module) -> impl Iterator<Item = &str> {
        self.rules(module)
            .into_iter()
            .flat_map(|r| r.targets.keys().map(String::as_str))
    }

    pub fn positions(&self) -> impl Iterator<Item = (Node, usize)> {
        self.visible
            .iter()
            .flat_map(|r| r.ordered.iter())
            .filter_map(|rule| Some((rule.body.clone(), rule.position?)))
    }
}

/// The signature and the body of a declaration.
pub(super) struct Header {
    from: String,
    to: String,
    input: Node,
    output: Node,
    rule: Rc<Rule>,
}

impl Header {
    pub fn read(d: &Driver<'_>, node: &Node, position: Option<usize>) -> Check<Self> {
        let [pat, target, body] = children(node, [K::CastPattern, K::CastTarget, K::CastBody])?;
        let [p, ty] = children(
            &one(&pat, K::Pattern)?,
            [K::IdentifierPattern, K::PatternTypeAnnotation],
        )?;
        let input = one(&ty, K::TypeExpression)?;
        let output = one(&target, K::TypeExpression)?;
        let pattern = Pattern::read(d, &input, &output)?;
        Ok(Self {
            from: pattern.source.text(d),
            to: pattern.target.text(d),
            input,
            output,
            rule: Rc::new(Rule {
                pattern,
                param: identifier(&p)?,
                body: single(&body)?,
                position,
            }),
        })
    }

    fn duplicate(&self) -> Diagnostic {
        error(
            self.output.parent().as_ref().unwrap(),
            Cause::InvalidConstruction,
        )
    }

    pub fn validate(self, d: &mut Driver<'_>, item: &Node) -> Check<()> {
        Rc::make_mut(&mut d.casts).checking = Some(self.rule.body.clone());
        let result = d.check_cast(item, &self.rule, &self.input, &self.output);
        Rc::make_mut(&mut d.casts).checking = None;
        result
    }
}

impl Driver<'_> {
    /// The module that wrote the boundary that is checked at `site`.
    pub(super) fn boundary(&self, site: &Node) -> Module {
        self.writer.unwrap_or_else(|| self.casts.module(site))
    }

    /// Check a boundary at a call for the function that wrote `annotation`.
    pub(super) fn writes<T>(
        &mut self,
        annotation: &Node,
        site: &Node,
        body: &Node,
        check: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let module = self.casts.module(annotation);
        let outer = self.writer.replace(module);
        let emitting = self.cps.is_some() && !self.casts.is_empty();
        let previous = if emitting {
            self.cps
                .as_mut()
                .unwrap()
                .cast_result
                .replace((site.clone(), body.clone()))
        } else {
            None
        };
        let result = check(self);
        if emitting {
            self.cps.as_mut().unwrap().cast_result = previous;
        }
        self.writer = outer;
        result
    }

    pub(super) fn declare_casts(
        &mut self,
        nodes: Vec<(usize, Node)>,
        link: Option<&Link>,
    ) -> Check<Vec<(usize, Header)>> {
        let mut headers = Vec::with_capacity(nodes.len());
        if nodes.is_empty() {
            return Ok(headers);
        }
        for (position, node) in nodes {
            let header = Header::read(self, &node, link.map(|_| position))
                .map_err(|e| self.locate(&node, e))?;
            if link.is_none() {
                self.install_cast(&header)?;
            }
            headers.push((position, header));
        }
        let Some(link) = link else {
            return Ok(headers);
        };
        let mut casts = Casts::default();
        let declared: HashMap<_, _> = headers.iter().map(|(i, h)| (*i, h)).collect();
        for scope in link.conversions() {
            let module = casts.visible.len();
            casts.roots.insert(scope.root.clone(), module);
            let outer = scope.parent.map(|i| casts.visible[i].clone());
            casts.visible.push(outer.unwrap_or_default());
            let start = casts.visible[module].ordered.len();
            let mut seen = std::collections::HashSet::new();
            for (position, import) in scope.added {
                // One declaration may arrive along several imports.
                if !seen.insert(position) {
                    continue;
                }
                let header = declared[&position];
                let table = Rc::make_mut(&mut casts.visible[module]);
                if let Some(old) = table.overlap(start, header) {
                    return Err(match import {
                        None if old.position.is_some_and(|p| link.declares(module, p)) => {
                            self.locate(&header.output, header.duplicate())
                        }
                        _ => {
                            let site = import.unwrap_or(header.output.parent().unwrap());
                            let issue =
                                Cause::Ambiguous(format!("{} -> {}", header.from, header.to));
                            self.locate(&site, error(&site, issue))
                        }
                    });
                }
                table.insert(header);
            }
        }
        self.casts = Rc::new(casts);
        Ok(headers)
    }

    pub(super) fn install_cast(&mut self, header: &Header) -> Check<()> {
        let casts = Rc::make_mut(&mut self.casts);
        if casts.visible.is_empty() {
            casts.visible.push(Rc::default());
        }
        let rules = Rc::make_mut(&mut casts.visible[0]);
        if rules.overlap(0, header).is_some() {
            return Err(header.duplicate());
        }
        rules.insert(header);
        Ok(())
    }
}
