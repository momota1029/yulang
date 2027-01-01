//! §6.3. The signatures in std::num determine which method has a
//! separate associated output. Both surface spellings use the same
//! scalar and list instructions after specialization.
use super::*;
use crate::effect::nominal::syntax::operators::Infix;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
}

impl Arithmetic {
    pub(in super::super) fn role(self) -> &'static str {
        match self {
            Self::Add => "Add",
            Self::Sub => "Sub",
            Self::Mul => "Mul",
            Self::Div => "Div",
            Self::Eq => "Eq",
        }
    }

    pub(in super::super) fn infix(self) -> Infix {
        match self {
            Self::Add => Infix::Add,
            Self::Sub => Infix::Sub,
            Self::Mul => Infix::Mul,
            Self::Div => Infix::Div,
            Self::Eq => Infix::Eq,
        }
    }

    pub(in super::super) fn read(op: Infix) -> Option<Self> {
        match op {
            Infix::Add => Some(Self::Add),
            Infix::Sub => Some(Self::Sub),
            Infix::Mul => Some(Self::Mul),
            Infix::Div => Some(Self::Div),
            Infix::Eq => Some(Self::Eq),
            _ => None,
        }
    }

    fn method(name: &str) -> Option<Self> {
        match name {
            "add" => Some(Self::Add),
            "sub" => Some(Self::Sub),
            "mul" => Some(Self::Mul),
            "div" => Some(Self::Div),
            "eq" => Some(Self::Eq),
            _ => None,
        }
    }
}

impl Catalog {
    pub(in super::super) fn open_cmp(&mut self, option_owner: Option<usize>) {
        self.cmp = true;
        self.option_owner = option_owner;
    }

    pub(in super::super) fn open_num(&mut self) {
        self.num = true;
    }

    // A hidden program declaration cannot shadow the implicitly opened
    // standard role in another band. This lookup is for a written name,
    // not for choosing the hidden role's method; other visible methods
    // still compete exactly as they do when no hidden role was loaded.
    pub(super) fn standard_operator_role(&self, name: &str, site: &Node) -> Option<Arithmetic> {
        let method = name.to_ascii_lowercase();
        let op = Arithmetic::method(&method)?;
        let opened = if op == Arithmetic::Eq {
            self.cmp
        } else {
            self.num
        };
        (opened
            && op.role() == name
            && !self
                .visible(&method, site)
                .any(|(role, _)| role.signature.name != name))
        .then_some(op)
    }

    pub(super) fn operator_role(&self, name: &str, site: &Node) -> Option<Arithmetic> {
        let op = self.arithmetic(&name.to_ascii_lowercase(), site)?;
        (op.role() == name).then_some(op)
    }

    pub(in super::super) fn arithmetic(&self, name: &str, site: &Node) -> Option<Arithmetic> {
        let op = Arithmetic::method(name)?;
        let visible = if op == Arithmetic::Eq {
            self.cmp && self.visible_role(op.role(), site).is_none()
        } else {
            self.num
        };
        (visible && !self.has(name, site)).then_some(op)
    }
}

pub(in super::super::super) fn operator_contract(root: &Node, comparison: bool) -> Check<()> {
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
        if (op == Arithmetic::Eq) != comparison
            || !seen.insert(op)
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
                (Arithmetic::Eq, None) => identifier(&result)? == "bool",
                (Arithmetic::Div, None) | (_, Some(_)) => false,
                (_, None) => acts::variable(&result)? == var,
            }
        {
            return Err(unsupported(&decl));
        }
    }
    if seen.len() != if comparison { 1 } else { 4 } {
        return Err(unsupported(root));
    }
    Ok(())
}
