//! §3b.1, §3b.4. The sweep sorts borrowed, unguarded intervals.
//! Keep the original order and ownership of all tests for lowering.
use super::super::super::{declarations, expressions::integer_digits, identifier, tokens};
use super::{Cause, Diagnostic, Expr, K, Node, Op, Value, error, one, unsupported};
use crate::{interval::Base, recursive::branch::Union};
use num_bigint::BigInt;

pub(super) enum Pattern {
    Bind(String),
    Bit(bool),
    Int {
        lo: Option<BigInt>,
        hi: Option<BigInt>,
    },
}

impl Pattern {
    pub fn read(types: &declarations::Scope, pat: &Node) -> Result<Self, Diagnostic> {
        if let Ok(head) = one(pat, K::IdentifierPattern) {
            let name = identifier(&head)?;
            return match name.as_str() {
                "true" | "false" => Ok(Self::Bit(name == "true")),
                "_" => Ok(Self::Bind(String::new())),
                _ if types.resolve(&head, None)?.is_none() => Ok(Self::Bind(name)),
                _ => Err(unsupported(&head)),
            };
        }
        if let Ok(n) = one(pat, K::IntegerPattern) {
            let v = number(&n)?;
            return Ok(Self::Int {
                lo: Some(v.clone()),
                hi: Some(v),
            });
        }
        let range = one(pat, K::RangePattern)?;
        let dots = tokens(&range)
            .next()
            .filter(|t| t.text() == "..")
            .ok_or_else(|| unsupported(&range))?;
        let mut bounds = range.children().peekable();
        let lo = bounds
            .next_if(|c| c.text_range().start() < dots.text_range().start())
            .as_ref()
            .map(number)
            .transpose()?;
        let hi = bounds.next().as_ref().map(number).transpose()?;
        if bounds.next().is_some() || (lo.is_none() && hi.is_none()) {
            return Err(unsupported(&range));
        }
        Ok(Self::Int { lo, hi })
    }

    pub fn binder(&self) -> String {
        match self {
            Self::Bind(n) => n.clone(),
            _ => String::new(),
        }
    }

    pub fn test<A>(self) -> Expr<A> {
        let bit = |b| Expr::Literal(Value::Bit(b));
        let input = || Expr::Read(0);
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

pub(super) fn cover<'a>(
    block: &Node,
    patterns: impl Iterator<Item = (&'a Pattern, bool)>,
) -> Result<(), Diagnostic> {
    let mut any = false;
    let mut bits = [false; 2];
    let mut numeric = false;
    let mut boolean = false;
    let mut intervals = Vec::new();
    for (pat, guarded) in patterns {
        match pat {
            Pattern::Bind(_) => any |= !guarded,
            Pattern::Bit(b) => {
                boolean = true;
                bits[*b as usize] |= !guarded;
            }
            Pattern::Int { lo, hi } => {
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
