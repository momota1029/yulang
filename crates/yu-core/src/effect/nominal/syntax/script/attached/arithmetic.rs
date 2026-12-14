//! §6.3. The signatures in std::num determine which method has a
//! separate associated output. Both surface spellings use the same
//! scalar and list instructions after specialization.
use super::*;
use crate::effect::nominal::syntax::operators::Infix;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
}

impl Arithmetic {
    pub(in super::super) fn role(self) -> &'static str {
        match self {
            Self::Add => "Add",
            Self::Sub => "Sub",
            Self::Mul => "Mul",
            Self::Div => "Div",
        }
    }

    pub(in super::super) fn infix(self) -> Infix {
        match self {
            Self::Add => Infix::Add,
            Self::Sub => Infix::Sub,
            Self::Mul => Infix::Mul,
            Self::Div => Infix::Div,
        }
    }

    pub(in super::super) fn read(op: Infix) -> Option<Self> {
        match op {
            Infix::Add => Some(Self::Add),
            Infix::Sub => Some(Self::Sub),
            Infix::Mul => Some(Self::Mul),
            Infix::Div => Some(Self::Div),
            _ => None,
        }
    }

    fn method(name: &str) -> Option<Self> {
        match name {
            "add" => Some(Self::Add),
            "sub" => Some(Self::Sub),
            "mul" => Some(Self::Mul),
            "div" => Some(Self::Div),
            _ => None,
        }
    }
}

impl Catalog {
    pub(in super::super) fn open_num(&mut self) {
        self.num = true;
    }

    pub(in super::super) fn arithmetic(&self, name: &str) -> Option<Arithmetic> {
        let op = Arithmetic::method(name)?;
        (self.num && !self.methods.contains_key(name)).then_some(op)
    }
}

pub(in super::super::super) fn num_contract(root: &Node) -> Check<()> {
    let mut seen = HashSet::new();
    for decl in root.children() {
        if decl.kind() != K::RoleDeclaration {
            return Err(unsupported(&decl));
        }
        let [head, block] = children(&decl, [K::TypeExpression, K::IndentedStatementBlock])?;
        let var = parameter(&one(&head, K::TypeApplyArgument)?)?;
        let (out, members) = roles::members(acts::statements(&block))?;
        let [(pat, None)] = members.as_slice() else {
            return Err(unsupported(&decl));
        };
        let [receiver, field, ann] = children(
            pat,
            [
                K::IdentifierPattern,
                K::PatternFieldTail,
                K::PatternTypeAnnotation,
            ],
        )?;
        let op = Arithmetic::method(&identifier(&field)?).ok_or_else(|| unsupported(&field))?;
        let sig = one(&ann, K::TypeExpression)?;
        let result = one(&one(&sig, K::TypeArrowTail)?, K::TypeExpression)?;
        if !seen.insert(op)
            || identifier(&head)? != op.role()
            || var.strip_prefix('\'') != Some(&identifier(&receiver)?)
            || acts::variable(&sig)? != var
            || result.first_child().is_some()
            || !match (op, out) {
                (Arithmetic::Div, Some(node)) => {
                    node.first_child().is_none()
                        && identifier(&node)? == "out"
                        && identifier(&result)? == "out"
                }
                (Arithmetic::Div, None) | (_, Some(_)) => false,
                (_, None) => acts::variable(&result)? == var,
            }
        {
            return Err(unsupported(&decl));
        }
    }
    if seen.len() != 4 {
        return Err(unsupported(root));
    }
    Ok(())
}
