use super::*;
use num_traits::ToPrimitive;

impl Driver<'_> {
    pub(super) fn conditional(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let mut arms = n.children();
        let arm = arms
            .next()
            .filter(|a| a.kind() == K::IfArm)
            .ok_or_else(|| unsupported(n))?;
        let other = arms.next();
        if other.as_ref().is_some_and(|a| a.kind() != K::ElseArm) || arms.next().is_some() {
            return Err(unsupported(n));
        }
        let condition = arm
            .first_child()
            .filter(|c| c.kind() == K::Condition)
            .ok_or_else(|| unsupported(&arm))?;
        let bit = self.expr(env, &single(&condition)?)?;
        let test = self.unless(bit, &condition)?;
        let join = self.open();
        let yes = self.expr(
            &mut env.clone(),
            &arm.last_child().ok_or_else(|| unsupported(&arm))?,
        )?;
        self.leave(Some(join), yes, n)?;
        self.patch(test);
        let no = if let Some(other) = other {
            self.expr(&mut env.clone(), &single(&other)?)?
        } else {
            Data::unit()
        };
        self.close(join, no, n)
    }

    pub(super) fn case(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        use super::super::branch::decision::{Case, Import};
        let case = Case::read(n)?;
        let subject = self.expr(env, &case.subject)?;
        if matches!(subject, Data::Scalar(..) | Data::Inferred(_) | Data::Never) {
            let defs = self
                .lib
                .script_case(&case, self.library.next_symbol(), &|id| match env
                    .get(id)
                    .or_else(|| self.globals.get(id))?
                {
                    Data::Scalar(_, Expr::Literal(v)) => Some(Import::Literal(v.clone())),
                    Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i)) => {
                        Some(Import::Capture(i - 1))
                    }
                    Data::Function(f) => self.library.symbol(id, &f.body).map(Import::Function),
                    _ => None,
                })?;
            let address = self.library.add_case(defs)?;
            return match subject {
                Data::Scalar(_, arg) | Data::Inferred(arg) => {
                    Ok(self.inferred(Expr::Call(address, Box::new(arg))))
                }
                // The scrutinee already left this path. Still check the arms.
                Data::Never => Ok(Data::Never),
                _ => Err(mismatch(&case.subject)),
            };
        }
        if case.label.is_some() {
            return Err(unsupported(n));
        }
        let arms = case.block;
        let Data::Symbol(label, payload) = subject else {
            return Err(mismatch(&case.subject));
        };
        for arm in arms.children().filter(|a| a.kind() == K::CaseArm) {
            let mut parts = arm.children();
            let pat = parts.next().ok_or_else(|| unsupported(&arm))?;
            let mut fields = pat.children();
            let tag = fields
                .next()
                .filter(|t| t.kind() == K::SymbolPattern)
                .ok_or_else(|| unsupported(&pat))?;
            if identifier(&tag)? != label {
                continue;
            }
            let mut local = env.clone();
            match (payload.as_ref(), fields.next()) {
                (Some(x), Some(field)) => self.bind(
                    &mut local,
                    &one(&field, K::Pattern)?,
                    x.as_ref().clone(),
                    &pat,
                )?,
                (None, None) => (),
                _ => return Err(error(&pat, Cause::Arity)),
            }
            let body = parts.next().ok_or_else(|| unsupported(&arm))?;
            if fields.next().is_some() || parts.next().is_some() {
                return Err(unsupported(&arm));
            }
            return self.expr(&mut local, &body);
        }
        Err(mismatch(&case.subject))
    }

    pub(super) fn assign(&mut self, env: &mut Env, site: &Node, nodes: &[Node]) -> Check<Data> {
        let [id, between @ .., tail] = nodes else {
            return Err(unsupported(site));
        };
        let name = tokens(id)
            .next()
            .and_then(|t| t.text().strip_prefix('&').map(|s| format!("${s}")))
            .ok_or_else(|| unsupported(id))?;
        let Data::Cell(slot) = self.lookup(env, &name, id)? else {
            return Err(mismatch(id));
        };
        let target = match between {
            [] => slot.as_ref(),
            [i] if i.kind() == K::IndexTail => {
                let key = single(&one(i, K::IndexItem)?)?;
                let Data::Scalar(_, Expr::Literal(Value::Num(pos))) = self.expr(env, &key)? else {
                    return Err(unsupported(&key));
                };
                let Data::List(xs) = slot.as_ref() else {
                    return Err(mismatch(id));
                };
                pos.to_usize()
                    .and_then(|i| xs.get(i))
                    .ok_or_else(|| unsupported(&key))?
            }
            _ => return Err(unsupported(site)),
        };
        let new = self.expr(env, &single(tail)?)?;
        self.write(target, new, site)?;
        Ok(Data::unit())
    }
}
