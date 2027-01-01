//! A kinded head keeps its declaration identity across lexical renaming.
//! A variable with arguments is a constructor, never a wildcard.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Constructor {
    Top,
    Scalar(Base),
    Unit,
    List,
    Enum(usize),
    Structure(usize),
    Tuple(usize),
}

impl Constructor {
    pub(in super::super) fn name(self, d: &Driver<'_>) -> String {
        match self {
            Self::Top => "any".into(),
            Self::Unit => "()".into(),
            Self::Scalar(b) => b.name().into(),
            Self::Enum(i) => d.types.enum_name(i).into(),
            Self::Structure(i) => d.attached.layout_by_id(i).unwrap().0.to_string(),
            Self::List => "list".into(),
            Self::Tuple(n) => format!("tuple/{n}"),
        }
    }

    pub(in super::super) fn arity(self, d: &Driver<'_>) -> usize {
        match self {
            Self::Top | Self::Unit | Self::Scalar(_) => 0,
            Self::List => 1,
            Self::Tuple(n) => n,
            Self::Enum(i) => d.types.layout(i).0,
            Self::Structure(i) => d.attached.layout_by_id(i).unwrap().1.arity,
        }
    }

    pub(in super::super) fn at(d: &Driver<'_>, ty: &Node) -> Option<Self> {
        let scope = d.types_at(ty);
        let mut key = identifier_text(ty).ok()?;
        let linked = d.link.and_then(|link| {
            link.applied_structure_annotation(ty)
                .or_else(|| link.structure_annotation(ty))
        });
        if let Some(name) = linked {
            return d.attached.layouts.get(name).map(|l| Self::Structure(l.id));
        }
        if d.is_list_annotation(ty) {
            return Some(Self::List);
        }
        if scope.aliases.unit(ty) {
            return Some(Self::Unit);
        }
        if let Some((owner, _)) = d.qualified_standard_enum(ty) {
            return Some(Self::Enum(owner));
        }
        for part in super::super::super::aliases::path_segments(&ty.green()) {
            let key = key.to_mut();
            key.push_str("::");
            key.push_str(part?);
        }
        if let Some(base) = scope.aliases.primitive_at(ty, &key) {
            return Some(Self::Scalar(base));
        }
        let name = d.annotated_layout(ty, &key);
        if let Some(layout) = d.attached.layouts.get(name) {
            return Some(Self::Structure(layout.id));
        }
        if key == "any" && scope.top_endpoint(ty) {
            return Some(Self::Top);
        }
        scope.owner(name).map(Self::Enum)
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Head {
    Known(Constructor),
    Param(String),
    Hole,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in super::super) struct Term {
    pub head: Head,
    pub args: Vec<Term>,
}

impl Term {
    pub(in super::super) fn known(c: Constructor) -> Self {
        Self {
            head: Head::Known(c),
            args: Vec::new(),
        }
    }

    // The caller splits the arrow and row; neither belongs to the head.
    pub(in super::super) fn read(d: &Driver<'_>, ty: &Node) -> Check<Self> {
        if let Some(template) = d.attached.aliases.applied_at(ty) {
            let actual = arguments(ty)
                .map(|arg| Self::read(d, &arg))
                .collect::<Check<Vec<_>>>()?;
            let (takes, written) = (template.params.len(), actual.len());
            if takes != written {
                return Err(Diagnostic::type_arity(ty, takes, written));
            }
            let body = d
                .attached
                .kinds
                .expansions
                .get(&template.id())
                .ok_or_else(|| unsupported(ty))?;
            let entries = template.params.iter().cloned().zip(actual).collect();
            let mut left = 4096;
            body.expansion(&entries, Budget::new(&mut left))
                .ok_or_else(|| unsupported(ty))?;
            return Ok(body.subst(&entries));
        }
        let mut value = if let Some(t) = tokens(ty).next()
            && (t.kind() == K::SigilIdentifier || t.text() == "_")
        {
            let head = if t.text() == "_" {
                Head::Hole
            } else {
                Head::Param(t.text().into())
            };
            Self {
                head,
                args: Vec::new(),
            }
        } else if let Some(group) = ty
            .children()
            .find(|n| n.kind() == K::ParenthesizedTypeGroup)
        {
            let mut items = group
                .children()
                .filter(|x| x.kind() == K::TypeExpression)
                .map(|x| Self::read(d, &x))
                .collect::<Check<Vec<_>>>()?;
            match items.len() {
                0 => Self::known(Constructor::Unit),
                1 if !tokens(&group).any(|t| t.kind() == K::Comma) => items.pop().unwrap(),
                n => Self {
                    head: Head::Known(Constructor::Tuple(n)),
                    args: items,
                },
            }
        } else {
            Self::known(Constructor::at(d, ty).ok_or_else(|| unsupported(ty))?)
        };
        for arg in arguments(ty) {
            value.args.push(Self::read(d, &arg)?);
        }
        Ok(value)
    }

    // Bound the expanded tree, not just the alias chain. Actual
    // arguments belong to the use site and are not substituted again.
    fn expansion(&self, vars: &HashMap<String, Self>, mut fuel: Budget<'_>) -> Option<()> {
        if let Head::Param(name) = &self.head
            && let Some(value) = vars.get(name)
        {
            value.expansion(&HashMap::new(), fuel.descend()?)?;
        }
        for a in &self.args {
            a.expansion(vars, fuel.descend()?)?;
        }
        Some(())
    }

    pub(in super::super) fn subst(&self, vars: &HashMap<String, Self>) -> Self {
        let mut term = match &self.head {
            Head::Param(name) if vars.contains_key(name) => vars[name].clone(),
            head => Self {
                head: head.clone(),
                args: Vec::new(),
            },
        };
        term.args.extend(self.args.iter().map(|a| a.subst(vars)));
        term
    }

    pub(in super::super) fn text(&self, d: &Driver<'_>) -> String {
        if let Head::Known(Constructor::Tuple(n)) = self.head
            && n == self.args.len()
        {
            let parts: Vec<_> = self.args.iter().map(|a| a.text(d)).collect();
            return format!("({}{})", parts.join(", "), if n == 1 { "," } else { "" });
        }
        let mut s = match &self.head {
            Head::Param(name) => name.clone(),
            Head::Hole => "_".into(),
            Head::Known(c) => c.name(d),
        };
        for a in &self.args {
            s.push(' ');
            let grouped = matches!(a.head, Head::Known(Constructor::Tuple(n)) if n == a.args.len());
            if a.args.is_empty() || grouped {
                s.push_str(&a.text(d));
            } else {
                s.push('(');
                s.push_str(&a.text(d));
                s.push(')');
            }
        }
        s
    }
}

impl Term {
    pub(in super::super) fn hole() -> Self {
        Self {
            head: Head::Hole,
            args: Vec::new(),
        }
    }

    pub(in super::super) fn of(c: Constructor, args: Vec<Self>) -> Self {
        Self {
            head: Head::Known(c),
            args,
        }
    }

    // Transparent aliases may expand to either ordinary value types
    // or applications whose constructor must be matched across uses.
    pub(in super::super) fn higher_order(&self, d: &Driver<'_>) -> bool {
        let higher = match self.head {
            Head::Param(_) => !self.args.is_empty(),
            Head::Known(c) => d.attached.kinds.higher.contains_key(&c),
            Head::Hole => false,
        };
        higher || self.args.iter().any(|t| t.higher_order(d))
    }

    pub(in super::super) fn concrete(&self) -> bool {
        matches!(self.head, Head::Known(_)) && self.args.iter().all(Self::concrete)
    }

    pub(in super::super) fn mentions(&self, name: &str) -> bool {
        matches!(&self.head,Head::Param(p) if p==name) || self.args.iter().any(|t| t.mentions(name))
    }

    // Merge only facts about the *same* constructor. An occurrence with
    // an empty payload (e.g. nil) contributes no evidence for its hole.
    pub(super) fn refine(&mut self, other: &Self) -> bool {
        if other.head == Head::Hole {
            return true;
        }
        if self.head == Head::Hole {
            *self = other.clone();
            return true;
        }
        self.head == other.head
            && self.args.len() == other.args.len()
            && self
                .args
                .iter_mut()
                .zip(&other.args)
                .all(|(a, b)| a.refine(b))
    }

    // TypeConstructors.recover / unique. Only the trailing argument
    // count comes from the pattern. All preceding parameters belong
    // to the key itself and must agree at every occurrence.
    pub(in super::super) fn constrain(
        &self,
        actual: &Self,
        vars: &mut HashMap<String, Self>,
    ) -> bool {
        if matches!(self.head, Head::Hole) || matches!(actual.head, Head::Hole) {
            return true;
        }
        let Some(n) = actual.args.len().checked_sub(self.args.len()) else {
            return false;
        };
        match &self.head {
            Head::Param(x) => {
                let fixed = Self {
                    head: actual.head.clone(),
                    args: actual.args[..n].to_vec(),
                };
                if !vars
                    .entry(x.clone())
                    .or_insert_with(Self::hole)
                    .refine(&fixed)
                {
                    return false;
                }
            }
            Head::Known(_) if n != 0 || self.head != actual.head => return false,
            _ => (),
        }
        self.args
            .iter()
            .zip(&actual.args[n..])
            .all(|(a, b)| a.constrain(b, vars))
    }
}
