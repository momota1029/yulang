//! One resolved case function with separately instantiated entry points.
//! Keep all actuals in the same ambient interval problem. The selected
//! arm can be emitted only after every static requirement is met.
use super::{
    Cause, Diagnostic, K, Node, Prelude,
    case_table::{Action, Kinds, Plan},
    declarations::Scope,
    error,
    expressions::{argument, constant},
    identifier,
    message::Part,
    unsupported,
};
use crate::{
    effect::{Instr, Value, fold::Atom, nominal::Subject},
    fatal::Exit,
    interval::{Base, Problem, Solution, Term},
    mono,
};
use std::{ops::Range, sync::Arc};

mod definition;

type Message = Vec<Part<Field>>;

pub(super) enum Field {
    Payload,
    Arg(usize),
}

pub struct Batch {
    pub solution: Solution,
    pub entries: Vec<Exit<Entry>>,
    pub unreachable: Vec<Range<usize>>,
}

pub struct Entry {
    pub input: mono::Value,
    pub image: mono::Image,
}

impl Prelude {
    /// The lines following the function are independent entry points,
    /// one per target. They are type checked together, never run here.
    pub fn compile_cases(
        &self,
        text: Arc<str>,
        targets: impl IntoIterator<Item = Term>,
        problem: Problem,
    ) -> Result<Batch, Diagnostic> {
        self.case_entries(&self.parse(text)?, targets, problem)
    }

    pub(super) fn case_entries(
        &self,
        root: &Node,
        targets: impl IntoIterator<Item = Term>,
        mut problem: Problem,
    ) -> Result<Batch, Diagnostic> {
        let mut scope = Scope::child(self.exports.clone());
        let mut lines = root.children().peekable();
        while let Some(decl) =
            lines.next_if(|n| matches!(n.kind(), K::EnumDeclaration | K::UseDeclaration))
        {
            scope.declare(&decl)?;
        }
        let binding = lines.next().ok_or_else(|| unsupported(root))?;
        let (name, plan) = definition::resolve(&scope, &binding)?;
        let mut targets = targets.into_iter();
        let mut calls = Vec::new();
        let mut args = Vec::with_capacity(plan.args.len());
        for line in lines {
            let target = targets.next().ok_or_else(|| error(&line, Cause::Arity))?;
            let (kinds, result) = instantiate(&scope, &plan, &name, &line, &mut args)?;
            if kinds.int {
                problem
                    .inequalities
                    .push((Term::Atom(Base::Int), target.clone()));
            }
            if kinds.bit {
                problem.inequalities.push((Term::Atom(Base::Bool), target));
            }
            calls.push(result);
        }
        if targets.next().is_some() || calls.is_empty() {
            return Err(error(root, Cause::Arity));
        }
        let solution = problem
            .prepare()
            .ok_or_else(|| error(root, Cause::InconsistentTypes))?;
        Ok(Batch {
            solution,
            entries: calls.into_iter().map(|x| x.map(Operand::emit)).collect(),
            unreachable: plan.unreachable,
        })
    }
}

enum Operand {
    Actual(Value),
    Literal(Atom),
}

impl Operand {
    fn emit(self) -> Entry {
        let (input, atom) = match self {
            Self::Actual(Value::Int(i)) => (mono::Value::Num(i.into()), Atom::Input),
            Self::Actual(Value::Bit(b)) => (mono::Value::Bit(b), Atom::Input),
            Self::Actual(Value::Tag(..)) => unreachable!("checked scalar"),
            Self::Literal(a) => (mono::Value::Num(0.into()), a),
        };
        let image = atom.image(&input).expect("scalar entry");
        Entry { input, image }
    }
}

fn require(kinds: &mut Kinds, value: &Value, site: &Node) -> Result<(), Diagnostic> {
    match value {
        Value::Int(_) => kinds.int = true,
        Value::Bit(_) => kinds.bit = true,
        Value::Tag(..) => return Err(unsupported(site)),
    }
    Ok(())
}

/// For a parameter without a supplied value, the only bound is the
/// target itself (CaseImage.eliminate). No fresh ambient ids are needed.
fn instantiate(
    scope: &Scope,
    plan: &Plan<Message>,
    name: &str,
    line: &Node,
    args: &mut Vec<Value>,
) -> Result<(Kinds, Exit<Operand>), Diagnostic> {
    if line.kind() != K::OperatorChain {
        return Err(unsupported(line));
    }
    let mut call = line.children();
    let head = call
        .next()
        .filter(|h| h.kind() == K::IdentifierExpression)
        .ok_or_else(|| unsupported(line))?;
    let callee = identifier(&head)?;
    if callee != name {
        return Err(error(&head, Cause::Unknown(callee)));
    }
    let subject = argument(&call.next().ok_or_else(|| error(line, Cause::Arity))?)?;
    let (owner, value) = scope.subject(&subject)?;
    if owner != plan.owner {
        return Err(error(&subject, Cause::WrongEnum));
    }
    let mut kinds = plan.fixed;
    let (key, payload) = match value {
        Subject::Null(k) => (k, None),
        Subject::Data(k, Instr::Lit(x)) => {
            let param = scope.layout(owner).1[k.tag].expect("unary constructor");
            if plan.params[param] {
                require(&mut kinds, &x, &subject)?;
            }
            (k, Some(x))
        }
        _ => return Err(unsupported(&subject)),
    };
    args.clear();
    for &used in &plan.args {
        let arg = argument(&call.next().ok_or_else(|| error(line, Cause::Arity))?)?;
        let value = constant(&arg)?;
        if used {
            require(&mut kinds, &value, &arg)?;
        }
        args.push(value);
    }
    if let Some(extra) = call.next() {
        return Err(error(&extra, Cause::Arity));
    }
    let out = match plan.action(key.tag) {
        Action::Abort(msg) => Exit::Abort(render(msg, payload.as_ref(), args)),
        Action::Payload => Exit::Return(Operand::Actual(payload.expect("payload binder"))),
        Action::Arg(i) => Exit::Return(Operand::Actual(args[*i].clone())),
        Action::Int(x) => Exit::Return(Operand::Literal(Atom::Int(*x))),
        Action::Bit(b) => Exit::Return(Operand::Literal(Atom::Bit(*b))),
    };
    Ok((kinds, out))
}

fn render(msg: &[Part<Field>], payload: Option<&Value>, args: &[Value]) -> Arc<str> {
    use std::fmt::Write;
    if let [Part::Text(text)] = msg {
        return text.clone();
    }
    let mut out = String::new();
    for part in msg {
        let value = match part {
            Part::Text(text) => {
                out.push_str(text);
                continue;
            }
            Part::Value(Field::Payload) => payload.expect("payload binder"),
            Part::Value(Field::Arg(i)) => &args[*i],
        };
        match value {
            Value::Int(i) => write!(out, "{i}").unwrap(),
            Value::Bit(b) => write!(out, "{b}").unwrap(),
            Value::Tag(..) => unreachable!("checked scalar"),
        }
    }
    out.into()
}
