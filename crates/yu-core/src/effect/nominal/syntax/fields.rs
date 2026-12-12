//! Resolve type parameters once at the declaration. Only parameters
//! outside the receiver are local to a field (§4.6).
use super::{
    Cause, Diagnostic, K, Node,
    acts::{Reader, statements},
    children,
    declarations::parameters,
    error, identifier, one, tokens, unsupported,
};
use crate::{
    effect::{
        field::{Arrow, Bound, Field, Return, Transfer},
        infer::Row,
    },
    interval::Term,
};
use std::collections::HashMap;

pub enum Argument {
    Value(Term),
    Effects(Row),
}

#[derive(Debug, PartialEq, Eq)]
pub enum FieldError {
    UnknownOwner,
    UnknownField,
    Arity,
    Kind(usize),
}

pub(super) struct Structure {
    pub(super) readers: HashMap<String, Reader>,
    kinds: Vec<Option<Kind>>,
    fields: HashMap<String, Signature>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Value,
    Effects,
}

struct Signature {
    index: usize,
    input: usize,
    output: usize,
    result: Option<usize>,
    accepts: Vec<Slot>,
    emits: Vec<Slot>,
}

enum Slot {
    Receiver(usize),
    Local(usize),
}

impl Structure {
    /// Substitute the arguments of a single-field construction with
    /// one value parameter and one operation row, in declaration order.
    pub(super) fn construct(
        &self,
        name: &str,
        value: Term,
        effects: Row,
    ) -> Result<Field, FieldError> {
        let v = Argument::Value(value);
        let e = Argument::Effects(effects);
        if self.fields.len() != 1 {
            return Err(FieldError::Arity);
        }
        let args = match self.kinds.as_slice() {
            // A missing occurrence leaves a parameter unconstrained.
            // The body must still pass the rigid effect check below.
            [Some(Kind::Value), Some(Kind::Effects) | None] => [v, e],
            [Some(Kind::Effects) | None, Some(Kind::Value)] => [e, v],
            _ => return Err(FieldError::Arity),
        };
        self.field(name, &args)
    }

    pub(super) fn slot(&self, name: &str) -> Option<usize> {
        self.fields.get(name).map(|s| s.index)
    }
    pub(super) fn field(&self, name: &str, args: &[Argument]) -> Result<Field, FieldError> {
        let sig = self.fields.get(name).ok_or(FieldError::UnknownField)?;
        if self.kinds.len() != args.len() {
            return Err(FieldError::Arity);
        }
        for (i, (arg, kind)) in args.iter().zip(&self.kinds).enumerate() {
            let actual = match arg {
                Argument::Value(_) => Kind::Value,
                Argument::Effects(_) => Kind::Effects,
            };
            if kind.is_some_and(|k| k != actual) {
                return Err(FieldError::Kind(i));
            }
        }
        let value = |i: usize| match &args[i] {
            Argument::Value(t) => t.clone(),
            _ => unreachable!("checked receiver argument"),
        };
        let row = |slots: &[Slot]| {
            let mut b = Bound::default();
            for slot in slots {
                match *slot {
                    Slot::Local(i) => {
                        b.params.insert(i);
                    }
                    Slot::Receiver(i) => {
                        let Argument::Effects(r) = &args[i] else {
                            unreachable!("checked receiver argument")
                        };
                        b.fixed.extend(r.iter().cloned());
                    }
                }
            }
            b
        };
        Ok(Field {
            expected: Arrow {
                input: value(sig.input),
                output: value(sig.output),
            },
            result: sig.result.map_or(Return::Unit, |i| Return::Value(value(i))),
            effects: Transfer::new(row(&sig.accepts), row(&sig.emits)),
        })
    }

    pub(super) fn parse(node: &Node) -> Result<Self, Diagnostic> {
        let mut parts = node.children().peekable();
        let params = parts
            .next_if(|n| n.kind() == K::DeclarationTypeParameterList)
            .map(|n| parameters(&n))
            .transpose()?
            .unwrap_or_default();
        let mut fields = HashMap::new();
        let mut readers = HashMap::new();
        let mut kinds = vec![None; params.len()];
        let mut add = |field: Node| {
            if field.kind() != K::StructField {
                return Err(unsupported(&field));
            }
            let name = identifier(&field)?;
            let mut scope = Variables {
                params: &params,
                kinds: &mut kinds,
                locals: HashMap::new(),
            };
            let sig = scope.signature(fields.len(), &one(&field, K::TypeExpression)?)?;
            if fields.insert(name.clone(), sig).is_some() {
                return Err(error(&field, Cause::Duplicate(name)));
            }
            Ok(())
        };
        if node.kind() == K::TypeDeclaration {
            let companion = parts
                .next()
                .filter(|n| n.kind() == K::DeclarationCompanion)
                .ok_or_else(|| unsupported(node))?;
            let body = one(&companion, K::DeclarationCompanionIndentedBody)?;
            let mut members = statements(&body);
            let inner = one(
                &members.next().ok_or_else(|| unsupported(&body))?,
                K::StructDeclaration,
            )?;
            if identifier(&inner)? != "self" || parts.next().is_some() {
                return Err(unsupported(node));
            }
            inner.children().try_for_each(&mut add)?;
            for member in members {
                let (name, reader) = Reader::parse(&one(&member, K::BindingStatement)?)?;
                if !fields.contains_key(&reader.field) {
                    return Err(error(&member, Cause::Unknown(reader.field)));
                }
                if fields.contains_key(&name) || readers.insert(name.clone(), reader).is_some() {
                    return Err(error(&member, Cause::Duplicate(name)));
                }
            }
        } else {
            parts.try_for_each(&mut add)?;
        }
        if fields.is_empty() {
            return Err(unsupported(node));
        }
        Ok(Self {
            kinds,
            fields,
            readers,
        })
    }
}

struct Variables<'a> {
    params: &'a HashMap<String, usize>,
    kinds: &'a mut [Option<Kind>],
    locals: HashMap<String, usize>,
}

impl Variables<'_> {
    fn signature(&mut self, index: usize, ty: &Node) -> Result<Signature, Diagnostic> {
        let [group, tail] = children(ty, [K::ParenthesizedTypeGroup, K::TypeArrowTail])?;
        if tokens(ty).next().is_some() {
            return Err(unsupported(ty));
        }
        let callback = one(&group, K::TypeExpression)?;
        let inner = one(&callback, K::TypeArrowTail)?;
        let input = self.value(&callback)?;
        let (accepts, output) = self.codomain(&inner)?;
        let (emits, result) = self.codomain(&tail)?;
        Ok(Signature {
            index,
            input,
            output: output.ok_or_else(|| unsupported(&inner))?,
            result,
            accepts,
            emits,
        })
    }

    fn codomain(&mut self, tail: &Node) -> Result<(Vec<Slot>, Option<usize>), Diagnostic> {
        if !tokens(tail).map(|t| t.kind()).eq([K::Arrow]) {
            return Err(unsupported(tail));
        }
        let ty = one(tail, K::TypeExpression)?;
        let mut parts = ty.children().peekable();
        let mut row = Vec::new();
        if let Some(effects) = parts.next_if(|n| n.kind() == K::BracketRow) {
            if tokens(&effects).any(|t| !matches!(t.kind(), K::LBracket | K::RBracket | K::Comma)) {
                return Err(unsupported(&effects));
            }
            for arg in effects.children() {
                if arg.kind() != K::TypeExpression || arg.children().next().is_some() {
                    return Err(unsupported(&arg));
                }
                row.push(self.slot(&arg, Kind::Effects)?);
            }
        }
        let result = if let Some(unit) = parts.next() {
            if unit.kind() != K::ParenthesizedTypeGroup
                || !tokens(&unit).map(|t| t.kind()).eq([K::LParen, K::RParen])
                || unit.children().next().is_some()
                || tokens(&ty).next().is_some()
                || parts.next().is_some()
            {
                return Err(unsupported(&ty));
            }
            None
        } else {
            Some(self.value(&ty)?)
        };
        Ok((row, result))
    }

    fn value(&mut self, ty: &Node) -> Result<usize, Diagnostic> {
        match self.slot(ty, Kind::Value)? {
            Slot::Receiver(i) => Ok(i),
            Slot::Local(_) => Err(unsupported(ty)),
        }
    }

    fn slot(&mut self, ty: &Node, kind: Kind) -> Result<Slot, Diagnostic> {
        let mut ts = tokens(ty);
        let id = ts
            .next()
            .filter(|t| t.kind() == K::SigilIdentifier)
            .ok_or_else(|| unsupported(ty))?;
        if ts.next().is_some() {
            return Err(unsupported(ty));
        }
        if let Some(&i) = self.params.get(id.text()) {
            if *self.kinds[i].get_or_insert(kind) != kind {
                return Err(unsupported(ty));
            }
            Ok(Slot::Receiver(i))
        } else {
            let next = self.locals.len();
            Ok(Slot::Local(
                *self.locals.entry(id.text().to_owned()).or_insert(next),
            ))
        }
    }
}
