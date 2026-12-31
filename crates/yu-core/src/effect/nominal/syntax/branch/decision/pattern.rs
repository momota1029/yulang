//! §3b.1, §3b.4. The sweep sorts borrowed, unguarded intervals.
//! Keep the original order and ownership of all tests for lowering.
use super::super::super::{declarations, expressions::integer_digits, identifier, tokens};
use super::{Cause, Diagnostic, Expr, K, Node, Op, Value, error, one, unsupported};
use crate::{interval::Base, recursive::branch::Union};
use num_bigint::BigInt;

pub(in super::super::super) struct Pattern {
    pub(in super::super::super) choices: Vec<Atom>,
    pub binders: Vec<String>,
}

// §3b.6′. An alias on the tail covers the entire disjunction.
// Keep tuple components intact; distributing their choices would
// generate a Cartesian product even before checking a guard.
pub fn alternatives(pat: &Node) -> Result<Vec<(Node, Vec<String>)>, Diagnostic> {
    alternatives_by(
        pat,
        false,
        None,
        |name, _| name,
        |head, _, aliases| (head, aliases),
    )
}

pub(crate) type SpannedAlternatives = Vec<(Node, Vec<(String, Node)>)>;

pub fn alternatives_with_sites(pat: &Node) -> Result<SpannedAlternatives, Diagnostic> {
    alternatives_by(
        pat,
        false,
        None,
        |name, site| (name, site),
        |head, _, aliases| (head, aliases),
    )
}

pub(crate) type BindingAlternative = (Node, Option<Node>, Vec<(String, Node)>);

// Name checking sees the same disjunction and as-pattern scope as scalar
// matching, but may descend through a structural tag to its payload.
pub(crate) fn binding_alternatives(pat: &Node) -> Result<Vec<BindingAlternative>, Diagnostic> {
    alternatives_by(
        pat,
        true,
        None,
        |name, site| (name, site),
        |head, payload, aliases| (head, payload, aliases),
    )
}

fn alternatives_by<T: Clone, R>(
    pat: &Node,
    structural: bool,
    annotation: Option<&Node>,
    alias: impl Fn(String, Node) -> T,
    build: impl Fn(Node, Option<Node>, Vec<T>) -> R,
) -> Result<Vec<R>, Diagnostic> {
    let mut todo = vec![(pat.clone(), Vec::new())];
    let mut out = Vec::new();
    while let Some((part, mut names)) = todo.pop() {
        let mut nodes = part.children().peekable();
        let head = nodes.next().ok_or_else(|| unsupported(&part))?;
        let payload = if structural && head.kind() == K::SymbolPattern {
            nodes
                .next_if(|n| matches!(n.kind(), K::PatternMlApplicationTail | K::PatternCallTail))
                .map(|tail| one(&tail, K::Pattern))
                .transpose()?
        } else {
            None
        };
        let right = nodes.next_if(|n| n.kind() == K::PatternAlternationTail);
        for tail in nodes {
            // A whole formal's written domain is checked separately.
            // Keep every other annotation (including a projected one)
            // outside this scalar coverage reader.
            if annotation == Some(&tail) {
                continue;
            }
            if tail.kind() != K::PatternAliasTail {
                return Err(unsupported(&tail));
            }
            let id = identifier(&tail)?;
            if id != "_" {
                names.push(alias(id, tail));
            }
        }
        if let Some(tail) = right {
            todo.push((one(&tail, K::Pattern)?, names.clone()));
        }
        if let Some(inner) = grouped_inner(&head) {
            todo.push((inner, names));
        } else {
            out.push(build(head, payload, names));
        }
    }
    Ok(out)
}

fn grouped_inner(head: &Node) -> Option<Node> {
    if head.kind() != K::ParenthesizedPattern || tokens(head).any(|t| t.kind() == K::Comma) {
        return None;
    }
    one(head, K::Pattern).ok()
}

pub(in super::super::super) fn ungroup(pat: &Node) -> Node {
    let mut pat = pat.clone();
    while let Some(inner) = one(&pat, K::ParenthesizedPattern)
        .ok()
        .as_ref()
        .and_then(grouped_inner)
    {
        pat = inner;
    }
    pat
}

// §3b.7. Grouping does not turn the subject into a projection. Tuples,
// alternative patterns, and packets keep their own lowerers.
pub(in super::super::super) fn case_annotation(
    types: &declarations::Scope,
    pat: &Node,
) -> Result<Option<(Pattern, Base, Node)>, Diagnostic> {
    let pat = ungroup(pat);
    let mut parts = pat.children();
    let Some(head) = parts.next().filter(|n| n.kind() == K::IdentifierPattern) else {
        return Ok(None);
    };
    let Some(ann) = parts
        .next()
        .filter(|n| n.kind() == K::PatternTypeAnnotation)
    else {
        return Ok(None);
    };
    if parts.next().is_some() {
        return Err(unsupported(&ann));
    }
    let Atom::Bind(name) = Atom::read(types, &head)? else {
        return Err(unsupported(&head));
    };
    if name.is_empty() {
        return Err(unsupported(&head));
    }
    let ty = one(&ann, K::TypeExpression)?;
    let leaf = super::super::super::aliases::ungroup_source(ty.clone());
    if leaf.first_child().is_some() {
        return Err(unsupported(&ty));
    }
    // Resolve the scalar at the written leaf; the caller still uses the
    // complete original annotation as the location of its type constraint.
    let base = Base::from_name(&super::super::annotations::nominal(types, &leaf)?)
        .ok_or_else(|| unsupported(&ty))?;
    Ok(Some((
        Pattern {
            choices: vec![Atom::Bind(name.clone())],
            binders: vec![name],
        },
        base,
        ty,
    )))
}

// A monomorphic operation arm deliberately uses only the whole
// named scalar-binder fragment of the ordinary annotation decoder.
// Other annotation forms belong to the existing pattern lowerer.
pub(in super::super::super) fn operation_annotation(
    types: &declarations::Scope,
    pat: &Node,
) -> Result<Option<(Pattern, Base, Node)>, Diagnostic> {
    let pat = ungroup(pat);
    let mut parts = pat.children();
    let Some(head) = parts.next().filter(|n| n.kind() == K::IdentifierPattern) else {
        return Ok(None);
    };
    let Some(ann) = parts
        .next()
        .filter(|n| n.kind() == K::PatternTypeAnnotation)
    else {
        return Ok(None);
    };
    if parts.next().is_some() {
        return Ok(None);
    }
    let ty = one(&ann, K::TypeExpression)?;
    let leaf = super::super::super::aliases::ungroup_source(ty);
    if leaf.first_child().is_some() || !tokens(&leaf).map(|t| t.kind()).eq([K::Identifier]) {
        return Ok(None);
    }
    let name = identifier(&leaf)?;
    let target = types.aliases.canonical_at(&leaf, &name);
    if (target == name && types.declared_type(&name)) || Base::from_name(target).is_none() {
        return Ok(None);
    }
    let name = identifier(&head)?;
    if matches!(name.as_str(), "_" | "true" | "false") || types.resolve(&head, None)?.is_some() {
        return Ok(None);
    }
    // The whole binder and its target are in the supported domain.
    // Use the same decoding and diagnostic as for an ordinary case.
    case_annotation(types, &pat)
}

impl Pattern {
    pub fn read(types: &declarations::Scope, pat: &Node) -> Result<Self, Diagnostic> {
        Self::read_alternatives(types, alternatives(pat)?)
    }

    /// Check the choices of a whole annotated scalar formal. The caller
    /// supplies the resolved input domain; no annotation on a branch or
    /// projected component is silently removed.
    pub fn read_formal_domain(
        types: &declarations::Scope,
        pat: &Node,
        annotation: &Node,
    ) -> Result<Self, Diagnostic> {
        Self::read_alternatives(
            types,
            alternatives_by(
                pat,
                false,
                Some(annotation),
                |name, _| name,
                |head, _, aliases| (head, aliases),
            )?,
        )
    }

    fn read_alternatives(
        types: &declarations::Scope,
        alternatives: Vec<(Node, Vec<String>)>,
    ) -> Result<Self, Diagnostic> {
        let mut choices = Vec::new();
        let mut binders = Vec::new();
        for (head, mut names) in alternatives {
            let atom = Atom::read(types, &head)?;
            if let Atom::Bind(id) = &atom
                && !id.is_empty()
            {
                names.push(id.clone());
            }
            names.sort_unstable();
            if let Some(pair) = names.windows(2).find(|p| p[0] == p[1]) {
                return Err(error(&head, Cause::Duplicate(pair[0].clone())));
            }
            if choices.is_empty() {
                binders = names;
            } else if binders != names {
                return Err(error(&head, Cause::AlternativeBindings));
            }
            choices.push(atom);
        }
        Ok(Self { choices, binders })
    }

    // One scalar pattern can be exhaustive even if none of its
    // alternatives binds the input. A single literal or one-sided
    // interval still has a gap.
    pub fn covers_alternatives(&self, site: &Node) -> bool {
        self.choices.len() > 1 && cover(site, std::iter::once((self, false))).is_ok()
    }

    // Fresh.PatternChoice.shared. All scalar binders read slot zero.
    pub fn test<A>(mut self) -> Expr<A> {
        let read = || Expr::Read(0);
        if self.choices.len() == 1 {
            return self.choices.pop().unwrap().test(read);
        }
        let rows = self
            .choices
            .into_iter()
            .map(|a| (a.test(read), Expr::Literal(Value::Bit(true))))
            .collect();
        Expr::Select(rows, Box::new(Expr::Literal(Value::Bit(false))))
    }
}

pub enum Atom {
    Bind(String),
    Bit(bool),
    Int {
        lo: Option<BigInt>,
        hi: Option<BigInt>,
    },
}

impl Atom {
    pub fn read(types: &declarations::Scope, head: &Node) -> Result<Self, Diagnostic> {
        if head.kind() == K::IdentifierPattern {
            let name = identifier(head)?;
            return match name.as_str() {
                "true" | "false" => Ok(Self::Bit(name == "true")),
                "_" => Ok(Self::Bind(String::new())),
                _ if types.resolve(head, None)?.is_none() => Ok(Self::Bind(name)),
                _ => Err(unsupported(head)),
            };
        }
        if head.kind() == K::IntegerPattern {
            let v = number(head)?;
            return Ok(Self::Int {
                lo: Some(v.clone()),
                hi: Some(v),
            });
        }
        if head.kind() != K::RangePattern {
            return Err(unsupported(head));
        }
        let range = head;
        let dots = tokens(range)
            .next()
            .filter(|t| t.text() == "..")
            .ok_or_else(|| unsupported(range))?;
        let mut bounds = range.children().peekable();
        let lo = bounds
            .next_if(|c| c.text_range().start() < dots.text_range().start())
            .as_ref()
            .map(number)
            .transpose()?;
        let hi = bounds.next().as_ref().map(number).transpose()?;
        if bounds.next().is_some() || (lo.is_none() && hi.is_none()) {
            return Err(unsupported(range));
        }
        Ok(Self::Int { lo, hi })
    }

    pub fn test<A>(self, input: impl Fn() -> Expr<A>) -> Expr<A> {
        let bit = |b| Expr::Literal(Value::Bit(b));
        let reject = |op, bound, next| {
            Expr::Branch(
                Box::new(Expr::Binary(
                    op,
                    // Integer.integer_input. Widening the comparison must not
                    // admit a fractional argument between consecutive bounds.
                    Box::new(Expr::Ascribe(Union::atom(Base::Int), Box::new(input()))),
                    Box::new(Expr::Literal(Value::Num(bound))),
                )),
                Box::new(bit(false)),
                Box::new(next),
            )
        };
        match self {
            Self::Bind(_) => bit(true),
            Self::Bit(true) => input(),
            Self::Bit(false) => {
                Expr::Branch(Box::new(input()), Box::new(bit(false)), Box::new(bit(true)))
            }
            Self::Int { lo, hi } => {
                let end = match hi {
                    None => bit(true),
                    Some(b) => reject(Op::Greater, b, bit(true)),
                };
                match lo {
                    None => end,
                    Some(a) => reject(Op::Less, a, end),
                }
            }
        }
    }
}

fn number(n: &Node) -> Result<BigInt, Diagnostic> {
    if n.kind() != K::IntegerPattern {
        return Err(unsupported(n));
    }
    let mut parts = tokens(n);
    let first = parts.next().ok_or_else(|| unsupported(n))?;
    let neg = first.text() == "-";
    let digits = if neg {
        parts.next().ok_or_else(|| unsupported(n))?
    } else {
        first
    };
    if parts.next().is_some() {
        return Err(unsupported(n));
    }
    let s = digits.text();
    let value = integer_digits(s.strip_prefix('-').unwrap_or(s), n)?;
    Ok(if neg || s.starts_with('-') {
        -value
    } else {
        value
    })
}

/// Normal returns in a catch use case exhaustiveness. Operation arms
/// instead require an irrefutable pattern to remove their key (§5.2).
pub(in super::super::super) fn cover<'a>(
    block: &Node,
    patterns: impl Iterator<Item = (&'a Pattern, bool)>,
) -> Result<(), Diagnostic> {
    let mut any = false;
    let mut bits = [false; 2];
    let mut numeric = false;
    let mut boolean = false;
    let mut intervals = Vec::new();
    for (pat, guarded) in patterns.flat_map(|(p, g)| p.choices.iter().map(move |a| (a, g))) {
        match pat {
            Atom::Bind(_) => any |= !guarded,
            Atom::Bit(b) => {
                boolean = true;
                bits[*b as usize] |= !guarded;
            }
            Atom::Int { lo, hi } => {
                numeric = true;
                if !guarded {
                    intervals.push((lo.as_ref(), hi.as_ref()));
                }
            }
        }
    }
    if numeric && boolean {
        return Err(error(block, Cause::InconsistentTypes));
    }
    if any || bits == [true, true] || covers_integers(intervals) {
        Ok(())
    } else {
        Err(error(block, Cause::NonExhaustiveCase))
    }
}

// Fresh.IntegerCoverage.swept. None on the left denotes minus infinity,
// None on the right denotes plus infinity. No machine integer sentinel.
fn covers_integers(mut spans: Vec<(Option<&BigInt>, Option<&BigInt>)>) -> bool {
    spans.sort_unstable_by_key(|&(lo, _)| lo);
    let mut start: Option<BigInt> = None;
    for (lo, hi) in spans {
        if lo > start.as_ref() {
            return false;
        }
        let Some(end) = hi else { return true };
        if start.as_ref().is_none_or(|x| x <= end) {
            start = Some(end + 1)
        }
    }
    false
}
