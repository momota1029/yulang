//! §6.5. The conversions that each module can see. They follow the names
//! of the module: its own, the public ones that a `*` import brings in, and
//! those of the modules around it that these do not hide.
use super::super::children;
use super::*;

#[derive(Clone)]
pub(super) struct Rule {
    pub param: String,
    pub body: Node,
    /// The place of the declaration in a linked program.
    pub position: Option<usize>,
}

// Index the visible rules by target, then source. A known expectation
// can rule out any conversion before the producer's type is available.
type Rules = HashMap<String, HashMap<String, Rule>>;

/// A module of this program. A bundled source has none and sees no rule.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Module(Option<usize>);

#[derive(Clone, Default)]
pub(super) struct Casts {
    // The modules of a linked program, by the root of their declarations.
    // A single file is one module and needs no lookup.
    roots: HashMap<Node, usize>,
    visible: Vec<Rc<Rules>>,
}

impl Casts {
    pub fn is_empty(&self) -> bool {
        self.visible.is_empty()
    }

    /// The module that contains `site`.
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

    pub fn get(&self, module: Module, from: &str, to: &str) -> Option<&Rule> {
        self.rules(module)?.get(to)?.get(from)
    }

    pub fn enters(&self, module: Module, to: &str) -> bool {
        self.rules(module).is_some_and(|r| r.contains_key(to))
    }

    /// Some rule starts or ends at `name`.
    pub fn mentions(&self, module: Module, name: &str) -> bool {
        self.rules(module)
            .is_some_and(|r| r.contains_key(name) || r.values().any(|from| from.contains_key(name)))
    }

    pub fn targets(&self, module: Module) -> impl Iterator<Item = &str> {
        self.rules(module)
            .into_iter()
            .flat_map(|r| r.keys().map(String::as_str))
    }

    /// The body of each rule with the place of its declaration.
    pub fn positions(&self) -> impl Iterator<Item = (Node, usize)> {
        let rules = self.visible.iter().flat_map(|rules| rules.values());
        rules
            .flat_map(|from| from.values())
            .filter_map(|rule| Some((rule.body.clone(), rule.position?)))
    }

    fn insert(&mut self, module: usize, header: &Header) -> Option<Rule> {
        Rc::make_mut(&mut self.visible[module])
            .entry(header.to.clone())
            .or_default()
            .insert(header.from.clone(), header.rule.clone())
    }
}

/// The signature and the body of a declaration.
pub(super) struct Header {
    from: String,
    to: String,
    input: Node,
    output: Node,
    rule: Rule,
}

impl Header {
    pub fn read(d: &Driver<'_>, node: &Node, position: usize) -> Check<Self> {
        let [pat, target, body] = children(node, [K::CastPattern, K::CastTarget, K::CastBody])?;
        let [p, ty] = children(
            &one(&pat, K::Pattern)?,
            [K::IdentifierPattern, K::PatternTypeAnnotation],
        )?;
        let input = one(&ty, K::TypeExpression)?;
        let output = one(&target, K::TypeExpression)?;
        let name = |ty: &Node| -> Check<String> {
            let declared = d.types_at(ty).aliases.declared_at(ty);
            let ty = declared.as_ref().unwrap_or(ty);
            if let Some(name) = d.link.and_then(|link| link.structure_annotation(ty)) {
                return Ok(name.to_owned());
            }
            Ok(d.types_at(ty)
                .aliases
                .canonical_at(ty, &identifier(ty)?)
                .to_owned())
        };
        Ok(Self {
            from: name(&input)?,
            to: name(&output)?,
            input,
            output,
            rule: Rule {
                param: identifier(&p)?,
                body: single(&body)?,
                position: d.link.map(|_| position),
            },
        })
    }

    fn duplicate(&self) -> Diagnostic {
        error(
            self.output.parent().as_ref().unwrap(),
            Cause::InvalidConstruction,
        )
    }

    // Publish each signature before solving the function SCCs. Check the
    // body in its declaration environment without its own rule.
    pub fn validate(self, d: &mut Driver<'_>, item: &Node) -> Check<()> {
        let module = d.casts.module(item).0.expect("a declared conversion");
        Rc::make_mut(&mut Rc::make_mut(&mut d.casts).visible[module])
            .get_mut(&self.to)
            .and_then(|rules| rules.remove(&self.from))
            .expect("registered cast");
        d.check_cast(item, &self.rule, &self.input, &self.output)?;
        Rc::make_mut(&mut d.casts).insert(module, &self);
        Ok(())
    }
}

impl Driver<'_> {
    /// The module that wrote the boundary that is checked at `site`.
    pub(super) fn boundary(&self, site: &Node) -> Module {
        self.writer.unwrap_or_else(|| self.casts.module(site))
    }

    /// Check a boundary at a call for the function that wrote `annotation`.
    pub(super) fn writes<T>(&mut self, annotation: &Node, check: impl FnOnce(&mut Self) -> T) -> T {
        let module = self.casts.module(annotation);
        let outer = self.writer.replace(module);
        let result = check(self);
        self.writer = outer;
        result
    }

    /// Install the declared conversions before any function is checked.
    pub(super) fn install_casts(&mut self, headers: &[(usize, Header)]) -> Check<()> {
        if headers.is_empty() {
            return Ok(());
        }
        let Some(link) = self.link else {
            return headers.iter().try_for_each(|(_, h)| self.install_cast(h));
        };
        let mut casts = Casts::default();
        let declared: HashMap<_, _> = headers.iter().map(|(i, h)| (*i, h)).collect();
        for scope in link.conversions() {
            let module = casts.visible.len();
            casts.roots.insert(scope.root.clone(), module);
            let outer = scope.parent.map(|i| casts.visible[i].clone());
            casts.visible.push(outer.unwrap_or_default());
            // A rule of this module hides the same one around it.
            let mut here = HashMap::new();
            for (position, import) in scope.added {
                let header = declared[&position];
                casts.insert(module, header);
                let Some(old) = here.insert((&header.from, &header.to), position) else {
                    continue;
                };
                // One declaration can arrive along several imports.
                if old == position {
                    continue;
                }
                return Err(match import {
                    None if link.declares(module, old) => {
                        self.locate(&header.output, header.duplicate())
                    }
                    _ => {
                        let site = import.unwrap_or(header.output.parent().unwrap());
                        let issue = Cause::Ambiguous(format!("{} -> {}", header.from, header.to));
                        self.locate(&site, error(&site, issue))
                    }
                });
            }
        }
        self.casts = Rc::new(casts);
        Ok(())
    }

    /// Install a rule of a program that is one module.
    pub(super) fn install_cast(&mut self, header: &Header) -> Check<()> {
        let casts = Rc::make_mut(&mut self.casts);
        if casts.visible.is_empty() {
            casts.visible.push(Rc::default());
        }
        match casts.insert(0, header) {
            None => Ok(()),
            Some(_) => Err(header.duplicate()),
        }
    }
}
