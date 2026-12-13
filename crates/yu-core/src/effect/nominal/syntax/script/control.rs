use super::super::children;
use super::*;
use num_traits::ToPrimitive;

impl Driver<'_> {
    pub(super) fn conditional(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let [arm, other] = children(n, [K::IfArm, K::ElseArm])?;
        let condition = arm
            .first_child()
            .filter(|c| c.kind() == K::Condition)
            .ok_or_else(|| unsupported(&arm))?;
        let bit = self.expr(env, &single(&condition)?)?;
        match bit {
            Data::Scalar(Base::Bool, Expr::Literal(Value::Bit(b))) => {
                let chosen = if b {
                    arm.last_child().ok_or_else(|| unsupported(&arm))?
                } else {
                    single(&other)?
                };
                self.expr(env, &chosen)
            }
            Data::Scalar(Base::Bool, _) => Err(unsupported(n)),
            _ => Err(mismatch(&condition)),
        }
    }

    pub(super) fn case(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let [subject, arms] = children(n, [K::CaseScrutinee, K::CaseBlock])?;
        let Data::Symbol(label, payload) = self.expr(env, &single(&subject)?)? else {
            return Err(mismatch(&subject));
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
        Err(mismatch(&subject))
    }

    // Non-escaping cells can be renamed on each write. A previous
    // read still denotes the immutable value it captured at that time.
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
        let new = self.expr(env, &single(tail)?)?;
        let mut value = slot.borrow().clone();
        match between {
            [] => value = new,
            [i] if i.kind() == K::IndexTail => {
                let key = single(&one(i, K::IndexItem)?)?;
                let Data::Scalar(_, Expr::Literal(Value::Num(pos))) = self.expr(env, &key)? else {
                    return Err(unsupported(&key));
                };
                let Data::List(xs) = &mut value else {
                    return Err(mismatch(id));
                };
                let cell = pos
                    .to_usize()
                    .and_then(|i| Rc::make_mut(xs).get_mut(i))
                    .ok_or_else(|| unsupported(&key))?;
                *cell = new;
            }
            _ => return Err(unsupported(site)),
        }
        *slot.borrow_mut() = value;
        Ok(Data::unit())
    }
}
