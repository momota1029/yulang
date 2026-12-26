//! §6.5. ParametricCasts.Rule.Valid, Instantiates and Overlaps.
//! Each declaration owns its variables. The two ends of one declaration
//! always share a substitution.
use super::*;
use std::collections::HashSet;

pub(in super::super) struct Pattern {
    pub source: Term,
    pub target: Term,
}

impl Pattern {
    pub(super) fn read(d: &Driver<'_>, input: &Node, output: &Node) -> Check<Self> {
        fn read(d: &Driver<'_>, ty: &Node) -> Check<Term> {
            // A trailing arrow cannot be erased when identifying an endpoint.
            if ty.descendants().any(|n| n.kind() == K::TypeArrowTail) {
                return Err(unsupported(ty));
            }
            let declared = d.types_at(ty).aliases.declared_at(ty);
            Term::read(d, declared.as_ref().unwrap_or(ty))
        }
        let source = read(d, input)?;
        let target = read(d, output)?;
        let mut counts = HashMap::new();
        let n = measure(d, input, &source, &mut counts, 1)?;
        let m = measure(d, output, &target, &mut counts, -1)?;
        if !counts.is_empty() && (m > n || counts.values().any(|&v| v < 0)) {
            return Err(mismatch(output));
        }
        Ok(Self { source, target })
    }

    pub(super) fn fire(&self, source: &Term) -> Option<Term> {
        let mut vars = HashMap::new();
        self.source
            .constrain(source, &mut vars)
            .then(|| self.target.subst(&vars))
    }

    pub(super) fn overlaps(&self, other: &Pattern) -> bool {
        if other.source.concrete() && other.target.concrete() {
            return self.fire(&other.source).as_ref() == Some(&other.target);
        }
        if self.source.concrete() && self.target.concrete() {
            return other.fire(&self.source).as_ref() == Some(&self.target);
        }
        // Unify the pair together. Unifying its components independently
        // loses equalities such as the two occurrences in box 'a -> 'a.
        let mut vars = HashMap::new();
        let mut pairs = vec![
            (Scoped(false, &self.target), Scoped(true, &other.target)),
            (Scoped(false, &self.source), Scoped(true, &other.source)),
        ];
        let mut seen = HashSet::new();
        while let Some((left, right)) = pairs.pop() {
            let a = left.resolve(&vars);
            let b = right.resolve(&vars);
            if !seen.insert((
                (a.0, std::ptr::from_ref(a.1)),
                (b.0, std::ptr::from_ref(b.1)),
            )) {
                continue;
            }
            if let Some(name) = a.variable() {
                if b.variable() != Some(name) {
                    if b.occurs(name, &vars) {
                        return false;
                    }
                    vars.insert(name, b);
                }
            } else if let Some(name) = b.variable() {
                if a.occurs(name, &vars) {
                    return false;
                }
                vars.insert(name, a);
            } else if a.1.head != b.1.head || a.1.args.len() != b.1.args.len() {
                return false;
            } else {
                pairs.extend(a.children().zip(b.children()));
            }
        }
        true
    }
}

fn measure<'a>(
    d: &Driver<'_>,
    ty: &Node,
    term: &'a Term,
    counts: &mut HashMap<&'a str, isize>,
    sign: isize,
) -> Check<usize> {
    match &term.head {
        Head::Known(c) if term.args.len() == c.arity(d) => (),
        Head::Known(_) => return Err(error(ty, Cause::Arity)),
        Head::Param(name) if term.args.is_empty() => *counts.entry(name).or_default() += sign,
        _ => return Err(unsupported(ty)),
    }
    let mut size = 1;
    for t in &term.args {
        size += measure(d, ty, t, counts, sign)?;
    }
    Ok(size)
}

#[derive(Clone, Copy)]
struct Scoped<'a>(bool, &'a Term);
type Variable<'a> = (bool, &'a str);
type Bindings<'a> = HashMap<Variable<'a>, Scoped<'a>>;

impl<'a> Scoped<'a> {
    fn variable(self) -> Option<Variable<'a>> {
        match &self.1.head {
            Head::Param(name) => Some((self.0, name)),
            _ => None,
        }
    }

    fn resolve(mut self, vars: &Bindings<'a>) -> Self {
        while let Some(next) = self.variable().and_then(|name| vars.get(&name)) {
            self = *next;
        }
        self
    }

    fn children(self) -> impl Iterator<Item = Self> {
        self.1.args.iter().map(move |arg| Self(self.0, arg))
    }

    // A = box A has no finite ground witness. Follow shared bindings
    // without expanding an exponentially repeated substitution.
    fn occurs(self, needle: Variable<'a>, vars: &Bindings<'a>) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            if let Some(name) = term.variable() {
                if name == needle {
                    return true;
                }
                if seen.insert(name)
                    && let Some(bound) = vars.get(&name)
                {
                    pending.push(*bound);
                }
            } else {
                pending.extend(term.children());
            }
        }
        false
    }
}
