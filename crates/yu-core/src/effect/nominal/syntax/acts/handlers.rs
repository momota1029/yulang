//! Compile a handler only after checking its scrutinee permission,
//! result arm and the types of state and continuation arguments.
use super::*;

pub(in super::super) fn lower(
    operation: impl Fn(&Node) -> Result<Operation, Diagnostic>,
    name: &str,
    param: &str,
    args: &Node,
    out: &Node,
    expr: &Node,
) -> Result<(Handler, Node, Node), Diagnostic> {
    let mut ps = args.children().peekable();
    let first = ps.next().ok_or_else(|| unsupported(args))?;
    let (state, action) = if let Some(second) = ps.next() {
        let (s, t) = annotated(&first)?;
        if variable(&t)? != param || t.children().next().is_some() || ps.next().is_some() {
            return Err(unsupported(args));
        }
        (Some(s), second)
    } else {
        (None, first)
    };
    let (x, t) = annotated(&action)?;
    let row = one(&t, K::BracketRow)?;
    let permit = one(&row, K::TypeExpression)?;
    if identifier(&permit)? != "_"
        || permit.children().next().is_some()
        || !tokens(&row)
            .map(|t| t.kind())
            .eq([K::LBracket, K::RBracket])
    {
        return Err(unsupported(&row));
    }
    let ret = one(out, K::TypeExpression)?;
    let r = variable(&t)?;
    if variable(&ret)? != r
        || ret.children().next().is_some()
        || state.as_ref() == Some(&x)
        || x == "_"
        || x == name
    {
        return Err(unsupported(out));
    }
    let result = if r == param { Ty::Param } else { Ty::Result };
    let catch = one(expr, K::CatchExpression)?;
    let [scrutinee, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock])?;
    if local(&one(&scrutinee, K::OperatorChain)?)? != x {
        return Err(unsupported(&scrutinee));
    }
    let mut table = Table::new();
    let mut normal = false;
    for arm in block
        .children()
        .filter(|c| c.kind() != K::CatchArmSeparator)
    {
        if arm.kind() != K::CatchArm {
            return Err(unsupported(&arm));
        }
        if let Ok([pat, body]) = children(&arm, [K::Pattern, K::OperatorChain]) {
            if normal || pattern(&pat)? == "_" || pattern(&pat)? != local(&body)? {
                return Err(unsupported(&arm));
            }
            normal = true;
            continue;
        }
        let [pat, k, body] = children(&arm, [K::Pattern, K::Pattern, K::OperatorChain])?;
        let mut head = pat.children();
        let op_name = head
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(&pat))?;
        let op = operation(&op_name)?;
        let tail = head.next().ok_or_else(|| unsupported(&pat))?;
        if head.next().is_some() {
            return Err(unsupported(&pat));
        }
        let arg = match (tail.kind(), op.input) {
            (K::PatternCallTail, Ty::Unit) => {
                empty_call(&tail)?;
                None
            }
            (K::PatternMlApplicationTail, Ty::Param) => Some(pattern(&one(&tail, K::Pattern)?)?),
            _ => return Err(unsupported(&tail)),
        };
        let cont = pattern(&k)?;
        let env = Env {
            state: state.as_deref(),
            arg: arg.as_deref(),
            cont: &cont,
            handler: name,
        };
        if arg.is_some() && arg == state
            || [&cont, name]
                .iter()
                .any(|n| *n != "_" && (env.arg == Some(*n) || env.state == Some(*n)))
            || cont == name
        {
            return Err(unsupported(&arm));
        }
        let rule = env.rule(&body, op.output, result)?;
        if table.insert(op.mark.clone(), rule).is_some() {
            return Err(error(&pat, Cause::Duplicate(identifier(&op_name)?)));
        }
    }
    if !normal {
        return Err(unsupported(&block));
    }
    Ok((
        Handler {
            has_state: state.is_some(),
            arms: table,
        },
        row,
        block,
    ))
}

fn annotated(node: &Node) -> Result<(String, Node), Diagnostic> {
    let [id, ty] = children(node, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
    Ok((identifier(&id)?, one(&ty, K::TypeExpression)?))
}

struct Env<'a> {
    state: Option<&'a str>,
    arg: Option<&'a str>,
    cont: &'a str,
    handler: &'a str,
}

impl Env<'_> {
    fn rule(&self, body: &Node, reply: Ty, result: Ty) -> Result<Arm, Diagnostic> {
        if let Ok([again, s, next]) = children(
            body,
            [
                K::IdentifierExpression,
                K::MlArgument,
                K::ColonApplicationTail,
            ],
        ) {
            if self.state.is_none() || identifier(&again)? != self.handler {
                return Err(unsupported(body));
            }
            let new = self.source(&one(&s, K::OperatorChain)?, Ty::Param)?;
            let value = self.resume(&one(&next, K::OperatorChain)?, reply)?;
            return Ok(Arm::Wrap(new, value));
        }
        if body.children().count() == 1 {
            return Ok(Arm::Finish(self.source(body, result)?));
        }
        Ok(Arm::Resume(self.resume(body, reply)?))
    }

    fn resume(&self, node: &Node, ty: Ty) -> Result<Source, Diagnostic> {
        let [head, tail] = children(
            node,
            [
                K::IdentifierExpression,
                if ty == Ty::Unit {
                    K::CallTail
                } else {
                    K::MlArgument
                },
            ],
        )?;
        if self.cont == "_" || identifier(&head)? != self.cont {
            return Err(unsupported(node));
        }
        if ty == Ty::Unit {
            empty_call(&tail)?;
            return Ok(Source::Unit);
        }
        self.source(&one(&tail, K::OperatorChain)?, ty)
    }

    fn source(&self, node: &Node, ty: Ty) -> Result<Source, Diagnostic> {
        let name = local(node)?;
        if ty != Ty::Param || name == "_" {
            return Err(unsupported(node));
        }
        if self.arg == Some(&name) {
            Ok(Source::Arg)
        } else if self.state == Some(&name) {
            Ok(Source::Param)
        } else {
            Err(error(node, Cause::Unknown(name)))
        }
    }
}
