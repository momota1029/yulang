//! Patterns extract components from one evaluated scrutinee. A failed
//! test branches directly to the next arm. Bindings and guards cannot
//! leak across that branch.
use super::*;
use crate::effect::nominal::syntax::script::bindings::BindingShape;
use crate::effect::nominal::syntax::{
    branch::decision::pattern::{Atom, alternatives},
    script::product,
};
mod choices;

#[derive(Default)]
pub(super) struct Miss {
    pub(super) sites: Vec<usize>,
    irrefutable: bool,
    pub(super) private: Option<Node>,
}

enum Subject {
    Value(Src),
    Fields(smallvec::SmallVec<[Src; 4]>),
}

pub(super) fn tuple_pattern(pattern: &Node) -> Option<Node> {
    let mut parts = pattern.children();
    let head = parts.next()?;
    (pattern.kind() == K::Pattern
        && head.kind() == K::ParenthesizedPattern
        && parts.next().is_none()
        && product::comma(&head))
    .then_some(head)
}

impl Compiler<'_> {
    // CaseFields.split. A tuple of existing locals is already stable
    // across failed arms. Keep the box if the subject required any
    // other instruction or an arm can bind or convert the whole tuple.
    fn subject(&mut self, block: &Node, start: usize, dst: u32, x: Src) -> Subject {
        let plain = Subject::Value(x);
        let [Instr::Build(out, index)] = self.p.code[start..] else {
            return plain;
        };
        if self.debug.is_some() || out != dst || x != Src::Local(dst) {
            return plain;
        }
        let Product::Tuple(args) = self.p.products[index as usize] else {
            return plain;
        };
        let fields = args.slice(&self.p);
        if !fields
            .iter()
            .all(|src| matches!(src, Src::Local(i) if *i < dst))
            || !block
                .children()
                .filter(|a| a.kind() == K::CaseArm)
                .all(|arm| {
                    arm.first_child()
                        .and_then(|p| tuple_pattern(&p))
                        .is_some_and(|p| p.children().count() == fields.len())
                })
        {
            return plain;
        }
        let subject = Subject::Fields(smallvec::SmallVec::from_slice(fields));
        debug_assert_eq!(self.p.products.len(), index as usize + 1);
        debug_assert_eq!(self.p.operands.len(), (args.first + args.count) as usize);
        self.p.code.pop();
        self.p.products.pop();
        self.p.operands.truncate(args.first as usize);
        self.top = dst;
        subject
    }
    pub(super) fn case(&mut self, n: &Node, d: usize) -> Check<Src> {
        use crate::effect::nominal::syntax::{branch::decision::Case, script::labels};
        let case = Case::read(n)?;
        if case.label.is_some()
            && let Some(arm) = labels::unit_arm(
                &case,
                self.bundled
                    .types_at(n, &self.facts.types, &self.lib.exports),
                &self.lib.exports,
            )
        {
            let old = self.bound.len();
            if let Some(name) = arm.binding {
                self.bind(&name, Src::Unit);
            }
            self.retries
                .push((arm.label, self.scopes.len(), self.p.code.len()));
            let value = self.expr(&arm.body, d + 1);
            self.retries.pop();
            self.close(old);
            return value;
        }
        let dst = self.top;
        let start = self.p.code.len();
        let x = self.expr(&case.subject, d)?;
        if case.label.is_some() || self.facts.separate.contains(&case.block) {
            let name = case
                .label
                .as_ref()
                .map(|n| labels::name(n).ok_or_else(|| unsupported(n)))
                .transpose()?;
            let params = [bindings::Param::transparent()];
            let id = self.reserve(&params);
            self.p.functions[id as usize].depth = Depth::Separate;
            let f = self.function_code(id, &params, name.as_deref(), None, d, |c| {
                c.case_arms(&case.block, Subject::Value(Src::Local(1)), c.top, d + 1)
            })?;
            Ok(self.call(dst, f, &[x]))
        } else {
            let subject = self.subject(&case.block, start, dst, x);
            self.case_arms(&case.block, subject, dst, d)
        }
    }

    fn case_arms(&mut self, block: &Node, subject: Subject, dst: u32, d: usize) -> Check<Src> {
        let fixed = self.top;
        let mut joins = Vec::new();
        for arm in block.children().filter(|a| a.kind() != K::CaseArmSeparator) {
            if arm.kind() != K::CaseArm {
                return Err(unsupported(&arm));
            }
            self.top = fixed;
            let old = self.bound.len();
            let mut failures = Miss::default();
            let parts = arm.children().collect::<Vec<_>>();
            let (pat, guard, body) = match parts.as_slice() {
                [p, rhs] => (p, None, rhs),
                [p, g, rhs] if g.kind() == K::CaseGuard => (p, Some(g), rhs),
                _ => return Err(unsupported(&arm)),
            };
            match &subject {
                Subject::Value(x) => {
                    // Only this outer pattern may consume the subject. Aliases
                    // or guards may still inspect it after a nested match.
                    if *x == Src::Local(dst) && fixed == dst + 1 && guard.is_none() {
                        failures.private = Some(pat.clone());
                    }
                    self.pattern(pat, *x, &mut failures, d)?;
                }
                Subject::Fields(fields) => {
                    let tuple = tuple_pattern(pat).ok_or_else(|| unsupported(pat))?;
                    for (part, &x) in tuple.children().zip(fields) {
                        self.pattern(&part, x, &mut failures, d + 2)?;
                    }
                }
            }
            if let Some(g) = guard {
                let cond = self.predicate(d, |c| c.expr(&one(g, K::OperatorChain)?, d + 1))?;
                failures.sites.push(self.emit(Instr::Unless(cond, 0)));
            }
            let answer = self.expr(body, d)?;
            self.place(dst, answer);
            joins.push(self.emit(Instr::Jump(0)));
            self.close(old);
            for site in failures.sites {
                self.patch(site);
            }
        }
        // Exhaustiveness is checked at the source boundary.
        self.emit(Instr::Missing);
        for site in joins {
            self.patch(site);
        }
        self.top = dst + 1;
        Ok(Src::Local(dst))
    }

    pub(super) fn bind_result(&mut self, p: &Node, x: Src, fixed: u32, d: usize) -> Check<()> {
        // Only a fresh RHS temporary can be replaced by the fields.
        // A parameter, scrutinee or alias may still refer to the tuple.
        if let Src::Local(i) = x
            && i >= fixed
            && p.kind() == K::ParenthesizedPattern
            && product::comma(p)
        {
            self.top = i;
        }
        self.destructure(p, x, d)
    }

    pub(super) fn destructure(&mut self, p: &Node, x: Src, d: usize) -> Check<()> {
        if let Some(plan) = self.facts.scalar_bindings.get(p).cloned() {
            // A checked scalar choice cannot miss. Each arm binds the
            // identical subject, so there is no branch or second read.
            let view = self.argument_shape(&plan.ty, 0)?;
            let checked = self.cast(x, view);
            for name in plan.names {
                self.bind(&name, checked);
            }
            return Ok(());
        }
        let mut failures = Miss {
            irrefutable: true,
            ..Miss::default()
        };
        self.pattern(p, x, &mut failures, d)?;
        if !failures.sites.is_empty() {
            return Err(unsupported(p));
        }
        Ok(())
    }

    fn test(&mut self, x: Src, op: Arithmetic, y: Src, fail: &mut Miss) {
        let i = self.top;
        let bit = self.produce(i, Instr::Binary(i, op, x, y));
        fail.sites.push(self.emit(Instr::Unless(bit, 0)));
        self.top = i;
    }

    pub(super) fn pattern(&mut self, p: &Node, x: Src, fail: &mut Miss, d: usize) -> Check<()> {
        if d >= 96 {
            return Err(unsupported(p));
        }
        match p.kind() {
            K::Pattern => {
                if fail.irrefutable
                    && let Some(head) = p.first_child()
                {
                    let whole = match head.kind() {
                        K::ListPattern => Some(BindingShape::read(p)?),
                        K::ParenthesizedPattern | K::RecordPattern
                            if p.children()
                                .skip(1)
                                .any(|tail| tail.kind() == K::PatternAliasTail) =>
                        {
                            // A whole-pattern annotation constrains both the
                            // product and its alias. Nested annotations apply
                            // only inside the head. Leave alternatives to the
                            // ordered case matcher.
                            BindingShape::read(p).ok()
                        }
                        _ => None,
                    };
                    if let Some(BindingShape {
                        head,
                        annotation,
                        aliases,
                    }) = whole
                    {
                        let checked = if let Some(ty) = annotation {
                            let tag = self.argument_shape(&ty, 0)?;
                            self.cast(x, tag)
                        } else {
                            x
                        };
                        if head.kind() == K::ListPattern {
                            self.list_pattern(&head, checked, fail, d)?;
                        } else {
                            self.pattern(&head, checked, fail, d + 1)?;
                        }
                        for (name, _) in aliases {
                            self.bind(&name, checked);
                        }
                        return Ok(());
                    }
                }
                if self.variant_pattern(p, x, fail, d)? {
                    return Ok(());
                }
                if p.children()
                    .any(|part| part.kind() == K::PatternAlternationTail)
                {
                    return self.choices(p, x, fail, d);
                }
                let mut parts = p.children();
                let first = parts.next().ok_or_else(|| unsupported(p))?;
                if let Some(ty) = parts.next() {
                    if ty.kind() == K::PatternAliasTail {
                        self.pattern(&first, x, fail, d + 1)?;
                        for alias in std::iter::once(ty).chain(parts) {
                            if alias.kind() != K::PatternAliasTail {
                                return Err(unsupported(&alias));
                            }
                            self.bind(&identifier(&alias)?, x);
                        }
                        return Ok(());
                    }
                    if ty.kind() != K::PatternTypeAnnotation || parts.next().is_some() {
                        return Err(unsupported(p));
                    }
                    let tag = self.argument_shape(&one(&ty, K::TypeExpression)?, 0)?;
                    let y = self.cast(x, tag);
                    return self.pattern(&first, y, fail, d + 1);
                }
                self.pattern(&first, x, fail, d + 1)?;
            }
            K::IdentifierPattern => {
                let name = bindings::binding_name(p)?;
                match name.as_str() {
                    "true" | "false" => {
                        self.test(x, Arithmetic::Eq, Src::Bit(name == "true"), fail)
                    }
                    _ => self.bind(&name, x),
                }
            }
            K::IntegerPattern | K::RangePattern => self.interval(p, x, fail)?,
            K::RuleLiteral | K::RuleExpression => self.recognize(p, x, fail)?,
            K::StringLiteral => {
                let y = self.interpolation(p, d)?;
                self.test(x, Arithmetic::Eq, y, fail);
            }
            K::ParenthesizedPattern if acts::empty_call(p).is_ok() => (),
            K::ParenthesizedPattern if !product::comma(p) => {
                self.pattern(&one(p, K::Pattern)?, x, fail, d + 1)?
            }
            K::ParenthesizedPattern => {
                let start = self.top;
                let len = p.children().count() as u32;
                self.emit(Instr::Unpack(start, x, len));
                self.top += len;
                for (i, part) in p.children().enumerate() {
                    self.pattern(&part, Src::Local(start + i as u32), fail, d + 1)?;
                }
            }
            K::ListPattern => self.list_pattern(p, x, fail, d)?,
            K::RecordPattern => self.record_pattern(p, x, fail, d)?,
            _ => return Err(unsupported(p)),
        }
        Ok(())
    }

    fn list_pattern(&mut self, p: &Node, x: Src, fail: &mut Miss, d: usize) -> Check<()> {
        if fail.irrefutable {
            // The ordinary checker already required a list at this exact
            // projection. A whole-list binding needs neither length nor slice.
            if let Some(id) =
                crate::effect::nominal::syntax::script::bindings::whole_list_binding(p)?
            {
                self.bind(&identifier(&id)?, x);
            }
            return Ok(());
        }
        let parts = p.children().collect::<Vec<_>>();
        let spread = parts
            .iter()
            .position(|n| n.kind() == K::ListPatternSpreadItem);
        let arity = parts.len() as i32 - i32::from(spread.is_some());
        let fixed = self.top;
        let gate = self.p.code.len();
        if self.debug.is_none() {
            let test = if spread.is_some() {
                ListTest::AtLeast(arity as u32)
            } else {
                ListTest::Exact(arity as u32)
            };
            fail.sites
                .push(self.emit(Instr::ListCase(fixed, x, test, 0)));
        } else {
            let n = self.project(self.top, x, Projection::Length);
            if spread.is_some() {
                self.test(n, Arithmetic::Greater, Src::Small(arity - 1), fail)
            } else {
                self.test(n, Arithmetic::Eq, Src::Small(arity), fail)
            }
            self.top = fixed;
        }
        for (i, item) in parts.iter().enumerate() {
            let (key, pat) = match spread {
                Some(s) if i == s => {
                    if item.first_child().is_none() {
                        continue;
                    }
                    (
                        Projection::Rest(i, parts.len() - i - 1),
                        one(item, K::Pattern)?,
                    )
                }
                Some(s) if i > s => (Projection::FromEnd(parts.len() - i), item.clone()),
                _ if item.kind() == K::Pattern => (Projection::Item(i), item.clone()),
                _ => return Err(unsupported(item)),
            };
            let v = self.project(self.top, x, key);
            self.pattern(&pat, v, fail, d + 1)?;
        }
        // Collapse only two adjacent projections. A nested test, cast,
        // or user operation in the head must precede the tail projection.
        if spread == Some(1)
            && arity == 1
            && let [
                Instr::ListCase(_, _, ListTest::AtLeast(1), _),
                Instr::Project(a, l, i),
                Instr::Project(b, r, j),
            ] = self.p.code[gate..]
            && a == fixed
            && b == fixed + 1
            && l == x
            && r == x
            && i + 1 == j
            && j as usize + 1 == self.p.projections.len()
            && matches!(
                self.p.projections.as_slice(),
                [.., Projection::Item(0), Projection::Rest(1, 0),]
            )
        {
            self.p.code.truncate(gate);
            self.p.projections.truncate(self.p.projections.len() - 2);
            let fused = self.emit(Instr::ListCase(fixed, x, ListTest::HeadTail, 0));
            debug_assert_eq!(fused, gate);
        }
        Ok(())
    }

    fn record_pattern(&mut self, p: &Node, x: Src, fail: &mut Miss, d: usize) -> Check<()> {
        let mut rest = None;
        for field in p.children() {
            if field.kind() == K::RecordPatternSpreadItem && rest.is_none() {
                rest = Some(field);
                continue;
            }
            if field.kind() != K::RecordPatternField {
                return Err(unsupported(&field));
            }
            let name = identifier(&field)?;
            let key = Arc::<str>::from(name.as_str());
            let dst = self.top;
            let parts = field.children().collect::<Vec<_>>();
            // §3b. A required pattern field can be optional in
            // the input. Test the parent before reading any child.
            if !fail.irrefutable && !parts.last().is_some_and(|p| p.kind() == K::OperatorChain) {
                let has = self.project(dst, x, Projection::Has(key.clone()));
                fail.sites.push(self.emit(Instr::Unless(has, 0)));
                self.top = dst;
            }
            match parts.as_slice() {
                [] => {
                    let v = self.project(dst, x, Projection::Named(key.clone()));
                    self.bind(&name, v);
                }
                [pat] if pat.kind() == K::Pattern => {
                    let v = self.project(dst, x, Projection::Named(key.clone()));
                    self.pattern(pat, v, fail, d + 1)?;
                }
                [pattern @ .., default]
                    if default.kind() == K::OperatorChain && pattern.len() <= 1 =>
                {
                    let has = self.project(dst, x, Projection::Has(key.clone()));
                    let gate = self.emit(Instr::Unless(has, 0));
                    let v = self.project(dst, x, Projection::Named(key.clone()));
                    let join = self.emit(Instr::Jump(0));
                    self.patch(gate);
                    self.top = dst;
                    let init = self.expr(default, d + 1)?;
                    self.place(dst, init);
                    self.patch(join);
                    if let [pat] = pattern {
                        self.pattern(pat, v, fail, d + 1)?;
                    } else {
                        self.bind(&name, v);
                    }
                }
                _ => return Err(unsupported(&field)),
            }
        }
        if let Some(rest) = rest
            && rest.first_child().is_some()
        {
            self.pattern(&one(&rest, K::Pattern)?, x, fail, d + 1)?;
        }
        Ok(())
    }
}
