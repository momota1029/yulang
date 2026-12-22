//! Match a directly constructed structural tag on its Boolean payload.
//! Read the same closed two-value pattern domain for constraints and execution.
use super::*;

const FALSE: u8 = 1;
const TRUE: u8 = 2;
const BOTH: u8 = FALSE | TRUE;

// A foreign tag has no constructed input here. Do not use a fresh binder
// port in place of a payload type established by another pattern on that tag.
#[derive(PartialEq, Eq)]
enum ForeignPayload {
    Unit,
    Boolean,
    Binder,
}

pub(in super::super) struct Arm {
    /// Values of the selected tag which admit this row, before its guard.
    bits: u8,
    pub(in super::super) binding: Option<(String, Option<String>)>,
    literal: Option<Node>,
    pub(in super::super) guard: Option<Node>,
    pub(in super::super) body: Node,
}

pub(in super::super) struct Case {
    pub(in super::super) argument: Node,
    pub(in super::super) arms: Vec<Arm>,
    label: String,
    pub(in super::super) covered: bool,
}

fn tagged_argument(subject: &Node) -> Option<(String, Node)> {
    let mut expr = subject.clone();
    loop {
        match expr.kind() {
            K::ParenthesizedExpression if !product::comma(&expr) => {}
            K::OperatorChain => {
                let mut parts = expr.children();
                let head = parts.next()?;
                if head.kind() == K::SymbolExpression
                    && let Some(tail) = parts.next()
                {
                    if parts.next().is_some() || !matches!(tail.kind(), K::MlArgument | K::CallTail)
                    {
                        return None;
                    }
                    return Some((identifier(&head).ok()?, single(&tail).ok()?));
                }
            }
            _ => return None,
        }
        expr = single(&expr).ok()?;
    }
}

impl Case {
    pub(in super::super) fn read(d: &Driver<'_>, subject: &Node, block: &Node) -> Option<Self> {
        let (label, argument) = tagged_argument(subject)?;
        let mut arms = Vec::new();
        let mut foreign = HashMap::new();
        let mut remaining = BOTH;
        let mut tested = false;
        for row in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pat, guard, body) = case_arm(&row).ok()?;
            let mut parts = pat.children();
            let head = parts.next()?;
            let name = identifier(&head).ok()?;
            let mut literal = None;
            let mut binding = None;
            let bits = match head.kind() {
                K::IdentifierPattern if name == "_" => BOTH,
                K::SymbolPattern => {
                    let same = name == label;
                    let (shape, foreign_payload) = if let Some(tail) = parts.next() {
                        if !matches!(
                            tail.kind(),
                            K::PatternMlApplicationTail | K::PatternCallTail
                        ) {
                            return None;
                        }
                        let child = one(&tail, K::Pattern).ok()?;
                        if let Some(bit) = plain_boolean_pattern(&child) {
                            let bits = if bit { TRUE } else { FALSE };
                            tested |= same && remaining & bits != 0;
                            literal = Some(child);
                            (bits, ForeignPayload::Boolean)
                        } else {
                            let found = d
                                .binding_name(&one(&child, K::IdentifierPattern).ok()?)
                                .ok()?;
                            if found != "_" {
                                binding = Some((found, (!same).then(|| name.clone())));
                            }
                            (BOTH, ForeignPayload::Binder)
                        }
                    } else if same {
                        // A bare structural tag means Unit, not either Boolean.
                        return None;
                    } else {
                        (BOTH, ForeignPayload::Unit)
                    };
                    if same {
                        shape
                    } else {
                        if let Some(previous) = foreign.get(&name)
                            && previous != &foreign_payload
                        {
                            return None;
                        }
                        foreign.insert(name, foreign_payload);
                        0
                    }
                }
                _ => return None,
            };
            if parts.next().is_some() {
                return None;
            }
            if guard.is_none() {
                remaining &= !bits;
            }
            arms.push(Arm {
                bits,
                binding,
                literal,
                guard,
                body,
            });
        }
        tested.then_some(Self {
            argument,
            arms,
            label,
            covered: remaining == 0,
        })
    }

    pub(super) fn lower(
        self,
        d: &mut Driver<'_>,
        env: &Env,
        subject: Data,
        site: &Node,
    ) -> Check<Data> {
        if !self.covered {
            return Err(error(site, Cause::NonExhaustiveCase));
        }
        let Data::Symbol(Tag::Symbol(label), Some(value)) = subject else {
            return if matches!(subject, Data::Never(_)) {
                Ok(subject)
            } else {
                Err(mismatch(site))
            };
        };
        if label != self.label {
            return Err(mismatch(site));
        }
        let raw = d.scalar_input(Rc::unwrap_or_clone(value), &self.argument);
        if matches!(raw, Data::Never(_)) {
            return Ok(raw);
        }
        let expr = raw.require(Base::Bool, &self.argument)?;
        let payload = if matches!(expr, Expr::Literal(_) | Expr::Read(_)) {
            Data::Scalar(Base::Bool, expr)
        } else {
            d.store(Base::Bool, expr)
        };
        let mut remaining = BOTH;
        let mut pending = Vec::new();
        let mut fallback = None;
        for arm in self.arms {
            if arm.bits & remaining == 0 {
                continue;
            }
            let mut local = env.clone();
            if let Some((id, None)) = arm.binding {
                local.insert(id, payload.clone());
            }
            let total = arm.bits & remaining == remaining;
            let test = if total {
                if let Some(guard) = &arm.guard {
                    d.condition_expr(&mut local, guard)?
                } else {
                    fallback = Some(d.scoped_expr(local, &arm.body)?);
                    break;
                }
            } else {
                let literal = arm.literal.as_ref().ok_or_else(|| unsupported(site))?;
                let test = d.match_pattern(env, &payload, literal)?.test;
                if let Some(guard) = &arm.guard {
                    // A mismatch skips the guard entirely; its false result
                    // moves to the next arm, never back to this pattern.
                    let miss = d.unless(test, literal)?;
                    let gate = d.condition_expr(&mut local, guard)?;
                    d.patch(miss);
                    d.merge(miss, gate, Data::literal(Value::Bit(false)), guard)?
                } else {
                    test
                }
            };
            if arm.guard.is_none() {
                remaining &= !arm.bits;
            }
            pending.push(d.begin_choice(test, &arm.body, |d| d.scoped_expr(local, &arm.body))?);
        }
        let mut result = fallback.ok_or_else(|| error(site, Cause::NonExhaustiveCase))?;
        for (test, skip, value) in pending.into_iter().rev() {
            d.patch(skip);
            result = d.merge(test, value, result, site)?;
        }
        Ok(result)
    }
}
