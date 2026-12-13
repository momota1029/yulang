//! The standard shallow junction handler, §5.9. Only the three operation
//! signatures are intrinsic. Quantification and iteration live in Yulang.
use super::super::{acts, children};
use super::*;
use crate::effect::Mark;

pub(super) struct Family {
    pub name: String,
    operations: HashMap<String, (Mark, Action)>,
}

#[derive(Clone, Copy)]
enum Action {
    Offer(bool),
    Finish,
}

pub(super) struct Boundary {
    id: usize,
    offers: Vec<usize>,
}

impl Family {
    fn resolve(decl: &Node, parent: u64) -> Check<Self> {
        let [name, body] = children(decl, [K::TypeExpression, K::IndentedStatementBlock])?;
        let mut operations = HashMap::new();
        for stmt in acts::statements(&body) {
            let (pat, rhs) = acts::member_parts(&one(&stmt, K::BindingStatement)?, &[K::OurKw])?;
            if rhs.is_some() {
                return Err(unsupported(&stmt));
            }
            let [id, ann] = children(&pat, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            let op = identifier(&id)?;
            let sig = one(&ann, K::TypeExpression)?;
            let mut parts = sig.children().peekable();
            let unit = parts.next_if(|t| t.kind() == K::ParenthesizedTypeGroup);
            let arrow = parts
                .next()
                .filter(|t| t.kind() == K::TypeArrowTail)
                .ok_or_else(|| unsupported(&sig))?;
            if parts.next().is_some() {
                return Err(unsupported(&sig));
            }
            let ret = one(&arrow, K::TypeExpression)?;
            let action = match (op.as_str(), unit, identifier(&ret)?.as_str()) {
                ("or" | "and", Some(u), "bool") if tokens(&sig).next().is_none() => {
                    acts::empty_call(&u)?;
                    Action::Offer(op == "or")
                }
                ("ret", None, "never") if identifier(&sig)? == "bool" => Action::Finish,
                _ => return Err(unsupported(&sig)),
            };
            let mark = Mark {
                parent,
                op: operations.len() as u64,
                weight: Vec::new(),
            };
            if operations.insert(op.clone(), (mark, action)).is_some() {
                return Err(error(&id, Cause::Duplicate(op)));
            }
        }
        if operations.len() != 3 {
            return Err(unsupported(decl));
        }
        Ok(Self {
            name: identifier(&name)?,
            operations,
        })
    }
}

impl Driver<'_> {
    pub(super) fn load_junction(&mut self) -> Check<()> {
        if self.junction.is_some() {
            return Ok(());
        }
        let module = self
            .lib
            .parse(include_str!("../../../../../../../lib/std/control/junction.yu").into())?;
        let mut items = module.children();
        let act = items
            .next()
            .filter(|n| n.kind() == K::ActDeclaration)
            .ok_or_else(|| unsupported(&module))?;
        self.junction = Some(Family::resolve(&act, self.lib.exports.acts.len() as u64)?);
        for item in items {
            self.declare(&item)?;
        }
        Ok(())
    }

    pub(super) fn operation(&mut self, env: &Env, op: &str, arg: Data, site: &Node) -> Check<Data> {
        let (mark, action) = self
            .junction
            .as_ref()
            .and_then(|f| f.operations.get(op))
            .ok_or_else(|| error(site, Cause::Unknown(op.into())))?;
        let Some(id) = env.condition else {
            return Err(error(site, Cause::Unhandled(mark.clone())));
        };
        if self.conditions.last().is_none_or(|b| b.id != id) {
            return Err(unsupported(site));
        }
        match *action {
            Action::Finish => {
                let v = self.boolean(arg, site)?;
                self.leave(Some(id), v, site)
            }
            Action::Offer(stop) => {
                if !matches!(arg, Data::Tuple(ref xs) if xs.is_empty()) {
                    return Err(mismatch(site));
                }
                let answer = self.cells.len();
                let bit = self.store(Base::Bool, Expr::Literal(Value::Bit(true)));
                self.conditions
                    .last_mut()
                    .unwrap()
                    .offers
                    .push(self.steps.len());
                self.steps.push(Step::Offer {
                    answer,
                    stop,
                    end: usize::MAX,
                });
                Ok(bit)
            }
        }
    }

    // The action may already have transferred control. Its fallthrough
    // slot is unreachable but the remaining source must still be checked.
    fn boolean(&mut self, value: Data, site: &Node) -> Check<Data> {
        match self.scalar_input(value, site) {
            Data::Never(_) => Ok(Data::literal(Value::Bit(false))),
            bit @ Data::Scalar(Base::Bool, _) => Ok(bit),
            x => Ok(self.store(Base::Bool, x.require(Base::Bool, site)?)),
        }
    }

    pub(super) fn condition(
        &mut self,
        env: &mut Env,
        site: &Node,
        run: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let id = self.open();
        let start = self.steps.len();
        let first = self.cells.len();
        let outer = env.condition.replace(id);
        self.conditions.push(Boundary {
            id,
            offers: Vec::new(),
        });
        let value = run(self, env)?;
        let boundary = self.conditions.pop().unwrap();
        env.condition = outer;
        let bit = self.boolean(value, site)?;
        let result = if self.labels[id].result.is_some() {
            self.close(id, bit, site)?
        } else {
            self.labels[id].closed = true;
            bit
        };
        if boundary.offers.is_empty() {
            return Ok(result);
        }
        // Give the result a fresh slot above every possible saved prefix.
        let value = self.cells.len();
        let out = self.store(Base::Bool, result.require(Base::Bool, site)?);
        let end = self.steps.len();
        for offer in boundary.offers {
            let Step::Offer { end: target, .. } = &mut self.steps[offer] else {
                unreachable!()
            };
            *target = end;
        }
        self.steps.push(Step::Resolve {
            start,
            first,
            value,
        });
        Ok(out)
    }
}
