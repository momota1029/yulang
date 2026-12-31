//! A local recursive handler initialized with an empty list. The slot
//! type identifies the exact delimiter and operation of its elements.
//! No search policy is encoded in the VM.
use super::super::super::{acts, branch::condition};
use super::*;
use crate::recursive::branch::handlers::ListStep;
use bindings::Param;

pub(super) struct Entry {
    pub function: String,
    pub queue: String,
    pub operation: usize,
}

pub(super) struct Split {
    site: Node,
    subject: Node,
    block: Node,
}

impl Catalog {
    // f(x: [p] _) = loop(x, []) with: our loop(action: [p] _, q) = catch action: ...
    pub(super) fn initialized(
        &self,
        outer: &[Param],
        chain: &Node,
        result: Option<&Node>,
        types: &declarations::Scope,
        owner: Option<&str>,
    ) -> Check<Option<Template>> {
        let Ok([callee, call, tail]) = children(
            chain,
            [K::IdentifierExpression, K::CallTail, K::WithBodyTail],
        ) else {
            return Ok(None);
        };
        let [Param::Pattern { node, .. }] = outer else {
            return Ok(None);
        };
        let Ok([id, ann]) = children(node, [K::IdentifierPattern, K::PatternTypeAnnotation]) else {
            return Ok(None);
        };
        let Ok([input, initial]) = children(&call, [K::OperatorChain, K::OperatorChain]) else {
            return Ok(None);
        };
        let Ok(list) = one(&initial, K::ListExpression) else {
            return Ok(None);
        };
        if list.first_child().is_some()
            || one(&input, K::IdentifierExpression)
                .and_then(|i| identifier(&i))
                .ok()
                .as_ref()
                != Some(&identifier(&id)?)
        {
            return Ok(None);
        }
        let block = one(&tail, K::IndentedStatementBlock)?;
        let mut stmts = acts::statements(&block);
        let Some(item) = stmts.next() else {
            return Ok(None);
        };
        if stmts.next().is_some() {
            return Ok(None);
        }
        let Ok((header, Some(body))) =
            acts::member_parts(&one(&item, K::BindingStatement)?, &[K::OurKw, K::PubKw])
        else {
            return Ok(None);
        };
        if condition::body(body.clone())
            .and_then(|n| one(&n, K::CatchExpression))
            .is_err()
        {
            return Ok(None);
        }
        let [name, args] = children(&header, [K::IdentifierPattern, K::PatternCallTail])?;
        let function = identifier(&name)?;
        let [action, state] = children(&args, [K::Pattern, K::Pattern])?;
        let [param, _] = children(&action, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
        let queue = identifier(&one(&state, K::IdentifierPattern)?)?;
        if function != identifier(&callee)?
            || function == queue
            || queue == "_"
            || queue == identifier(&param)?
            || function == identifier(&param)?
        {
            return Err(unsupported(&header));
        }
        let params = [action, state].map(Param::read);
        let names = [queue.clone(), identifier(&param)?].into_iter().collect();
        let mut t = self
            .handler(&params, &body, result, types, owner, &names)?
            .ok_or_else(|| unsupported(&body))?;
        let (permission, ty) = self.handler_signature(&ann, types)?;
        if t.ty != ty
            || t.queue.is_some()
            || t.arms
                .operations
                .iter()
                .any(|(op, _, _)| !permission.allows(self.ops[*op].mark.parent))
        {
            return Err(error(&ann, Cause::InvalidHandler));
        }
        let mut captured = t
            .arms
            .operations
            .iter()
            .filter(|(_, _, k)| k != "_")
            .map(|(op, _, _)| *op);
        let operation = captured.next().ok_or_else(|| unsupported(&body))?;
        if captured.any(|op| op != operation)
            || !matches!(self.ops[operation].output, Ty::Scalar(_) | Ty::Unit)
        {
            return Err(unsupported(&body));
        }
        t.queue = Some(Entry {
            function,
            queue,
            operation,
        });
        Ok(Some(t))
    }
}

impl Driver<'_> {
    pub(in super::super) fn append_shot(
        &mut self,
        from: usize,
        right: Data,
        site: &Node,
    ) -> Check<Data> {
        let Kind::Queue(owner, operation) = Event::kind(&self.publish, from) else {
            return Err(mismatch(site));
        };
        let Data::List(xs) = right else {
            return Err(mismatch(site));
        };
        let [Data::Resume(k)] = &*xs else {
            return Err(mismatch(site));
        };
        if k.owner != owner || k.operation != operation || k.source.is_some() {
            return Err(mismatch(site));
        }
        let to = self.opaque(Kind::Queue(owner, operation));
        self.emit_control(Control::List(ListStep::Push {
            from,
            owner,
            operation,
            to,
        }));
        Ok(Data::Queue(to))
    }

    // Inspect the lexical binding without evaluating the scrutinee.
    // The continuation can be live in either branch. A case on an
    // ordinary list or on the operation argument keeps its usual path.
    pub(super) fn queue_split(&self, env: &Env, body: &Node, abortive: bool) -> Option<Split> {
        let site = condition::body(body.clone()).ok()?;
        let case = one(&site, K::CaseExpression).ok()?;
        let [subject, block] = children(&case, [K::CaseScrutinee, K::CaseBlock]).ok()?;
        let subject = one(&subject, K::OperatorChain).ok()?;
        if let Ok(head) = one(&subject, K::IdentifierExpression) {
            let key = identifier(&head).ok()?;
            if !matches!(env.local_at(self, &key, &head), Some(Data::Queue(_))) {
                return None;
            }
        } else if !abortive {
            // The existing abortive path can also split a computed queue.
            return None;
        }
        Some(Split {
            site,
            subject,
            block,
        })
    }

    // Both paths finish the current arm. A tail resume therefore
    // needs neither a second merge register nor a saved return frame.
    pub(super) fn split_shots(
        &mut self,
        env: &Env,
        split: Split,
        mut k: Resumption,
        results: &mut Vec<Port>,
    ) -> Check<()> {
        let Split {
            site,
            subject,
            block,
        } = split;
        let Data::Queue(from) = self.expr(&mut env.clone(), &subject)? else {
            return Err(mismatch(&subject));
        };
        let owner = k.owner;
        let op = k.operation;
        if Event::kind(&self.publish, from) != Kind::Queue(owner, op) {
            return Err(mismatch(&subject));
        }
        let QueueCase {
            nil,
            head,
            tail,
            nonempty,
        } = QueueCase::read(&block)?;
        let answer = self.opaque(Kind::Queued(owner, op));
        let rest = self.opaque(Kind::Queue(owner, op));
        let empty = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        self.emit_control(Control::List(ListStep::Pop {
            from,
            answer,
            rest,
            empty,
        }));
        let skip = self.unless(Data::Scalar(Base::Bool, Expr::Read(empty + 1)), &subject)?;
        let result = self.expr(&mut env.clone(), &nil)?;
        let source = self.port(result, &nil)?;
        self.finish_arm(owner, source, results);
        self.patch(skip);
        // The computation itself may have type never. The empty
        // alternative then supplies the first returning port.
        if matches!(k.wrapped, Port::Never) {
            k.wrapped = self.join_arms(results, &site)?;
        }
        let mut local = env.clone();
        let saved = Data::Resume(Rc::new(Resumption {
            source: Some(answer),
            ..k
        }));
        self.bind(&mut local, &head, saved, &head)?;
        self.bind(&mut local, &tail, Data::Queue(rest), &tail)?;
        let result = self.expr(&mut local, &nonempty)?;
        let source = self.port(result, &nonempty)?;
        self.finish_arm(owner, source, results);
        Ok(())
    }
}

// A saved shot and its tail must use the same operation's queue.
struct QueueCase {
    pub nil: Node,
    pub head: Node,
    pub tail: Node,
    pub nonempty: Node,
}

impl QueueCase {
    fn read(block: &Node) -> Check<Self> {
        let mut nil = None;
        let mut cons = None;
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pat, None, body) = super::super::control::case_arm(&arm)? else {
                return Err(unsupported(&arm));
            };
            let rhs = condition::body(body)?;
            let list = one(&pat, K::ListPattern)?;
            if list.first_child().is_none() && nil.is_none() {
                nil = Some(rhs);
            } else if cons.is_none() {
                let [head, tail] = children(&list, [K::Pattern, K::ListPatternSpreadItem])?;
                cons = Some((head, one(&tail, K::Pattern)?, rhs));
            } else {
                return Err(unsupported(&arm));
            }
        }
        let (Some(nil), Some((head, tail, nonempty))) = (nil, cons) else {
            return Err(error(block, Cause::NonExhaustiveCase));
        };
        Ok(Self {
            nil,
            head,
            tail,
            nonempty,
        })
    }
}
