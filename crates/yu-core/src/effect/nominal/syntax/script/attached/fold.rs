//! §6.2. Check projected Fold dictionaries before specializing a call.
//! The seed and callback are rigid. Traversal order belongs to the
//! implementation, including repeated or omitted projections.
use super::super::super::expressions::strip;
use super::*;

pub(super) struct Plan {
    identity: usize,
    fields: Rc<[String]>,
    item: Option<Item>,
}

// The covariant nominal fragment currently carries one child port.
// A nullary structure has a constant associated type instead.
pub(in super::super) enum Item {
    Fixed(Base),
    Parameter(Vec<String>),
}

impl<'lib> Driver<'lib> {
    // The bundled Fold default is an exact forwarding definition.
    // Both dispatch paths apply the same resolved function to the receiver.
    pub(in super::super) fn fold_default(&self, name: &str) -> Option<&'lib str> {
        if !self.attached.fold || self.attached.methods.contains_key(name) {
            return None;
        }
        let path = self.lib.fold_default(name)?;
        // Companion modules are loaded on demand. Interface inference
        // itself runs without a lookup table to avoid circular loading.
        (self.bundled.imported(path).is_some()
            || self.interfaces.is_some() && path.starts_with("std::data::list::"))
        .then_some(path)
    }
}

impl Catalog {
    pub(in super::super) fn open_fold(&mut self) {
        self.fold = true;
    }

    pub(in super::super) fn fold_method(&self, name: &str) -> bool {
        name == "fold" && self.fold && !self.methods.contains_key(name)
    }

    pub(in super::super) fn fold_item(&self, owner: &str) -> Option<(usize, &Item)> {
        let plan = self.traversals.get(owner)?.as_ref()?;
        Some((plan.identity, plan.item.as_ref()?))
    }

    pub(in super::super) fn traversal_fields(&self, name: &str) -> Option<Rc<[String]>> {
        Some(self.traversals.get(name)?.as_ref()?.fields.clone())
    }

    pub(in super::super) fn projections(&self, name: &str, site: &Node) -> Check<Rc<[String]>> {
        self.traversals
            .get(name)
            .ok_or_else(|| error(site, Cause::Unknown("Fold".into())))?
            .as_ref()
            .map(|plan| plan.fields.clone())
            .ok_or_else(|| error(site, Cause::Ambiguous("Fold".into())))
    }

    pub(super) fn attach_fold(
        &mut self,
        owner: &str,
        fields: &Shape,
        block: &Node,
        vars: &HashMap<String, usize>,
    ) -> Check<()> {
        let (item, members) = roles::members(acts::statements(block))?;
        let output = item.ok_or_else(|| error(block, Cause::Unknown("item".into())))?;
        if identifier(&output)? != "item" {
            return Err(error(&output, Cause::Unknown(identifier(&output)?)));
        }
        let ty = one(&output, K::TypeExpression)?;
        let mut item = result_type(&self.aliases, &ty)?;
        if let ResultType::Param(name) = &mut item {
            let index = vars
                .get(name)
                .ok_or_else(|| error(&ty, Cause::Unknown(name.clone())))?;
            *name = fields
                .vars
                .iter()
                .find(|(_, i)| *i == index)
                .ok_or_else(|| unsupported(&ty))?
                .0
                .clone();
        }
        let [(pat, Some(body))] = members.as_slice() else {
            return Err(error(block, Cause::InvalidConstruction));
        };
        let mut parts = pat.children();
        let receiver = parts
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(pat))?;
        let method = parts
            .next()
            .filter(|n| n.kind() == K::PatternFieldTail)
            .ok_or_else(|| unsupported(pat))?;
        if identifier(&method)? != "fold" {
            return Err(error(&method, Cause::Unknown(identifier(&method)?)));
        }
        let mut names = vec![identifier(&receiver)?];
        for tail in parts {
            if !matches!(
                tail.kind(),
                K::PatternMlApplicationTail | K::PatternCallTail
            ) {
                return Err(unsupported(&tail));
            }
            for p in tail.children() {
                let id = identifier(&one(&p, K::IdentifierPattern)?)?;
                if id != "_" && names.contains(&id) {
                    return Err(error(&p, Cause::Duplicate(id)));
                }
                names.push(id);
            }
        }
        let [this, seed, step] = names.as_slice() else {
            return Err(error(pat, Cause::Arity));
        };
        let mut chain = strip(body)?;
        let mut order = Vec::new();
        loop {
            let mut call = chain.children();
            let fun = call
                .next()
                .filter(|n| n.kind() == K::IdentifierExpression)
                .ok_or_else(|| unsupported(&chain))?;
            let name = identifier(&fun)?;
            if name == *seed && name != "_" && call.next().is_none() {
                break;
            }
            if name != *step || name == "_" {
                return Err(mismatch(&fun));
            }
            let args = call.collect::<Vec<_>>();
            let (previous, arg) = match args.as_slice() {
                [a, b]
                    if a.kind() == K::MlArgument
                        && matches!(b.kind(), K::MlArgument | K::ColonApplicationTail) =>
                {
                    (single(a)?, single(b)?)
                }
                [both] if both.kind() == K::CallTail => {
                    let [a, b] = children(both, [K::OperatorChain, K::OperatorChain])?;
                    (a, b)
                }
                _ => return Err(unsupported(&chain)),
            };
            let [base, field] = children(&strip(&arg)?, [K::IdentifierExpression, K::FieldTail])?;
            if identifier(&base)? != *this || this == "_" {
                return Err(mismatch(&base));
            }
            let key = identifier(&field)?;
            let actual = fields
                .types
                .get(&key)
                .ok_or_else(|| error(&field, Cause::Unknown(key.clone())))?;
            if result_type(&self.aliases, actual)? != item {
                return Err(mismatch(&field));
            }
            order.push(key);
            chain = strip(&previous)?;
        }
        // Fresh.Effect.ScriptRows.Fold.Body.lower. The innermost call happens first.
        order.reverse();
        let identity = self.traversals.len();
        let item = match item {
            ResultType::Atom(base) if fields.vars.is_empty() => Some(Item::Fixed(base)),
            ResultType::Param(_) if fields.vars.len() == 1 => Some(Item::Parameter(
                fields
                    .ordered
                    .iter()
                    .filter(|(_, ty)| ty.is_none())
                    .map(|(name, _)| name.clone())
                    .collect(),
            )),
            _ => None,
        };
        self.traversals
            .entry(owner.into())
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Plan {
                identity,
                fields: order.into(),
                item,
            }));
        Ok(())
    }
}

// Check the shared signature once per prelude before allowing the
// specialized graph and code generator to implement this standard role.
pub(in super::super::super) fn fold_contract(root: &Node) -> Check<HashMap<String, String>> {
    let decl = one(root, K::RoleDeclaration)?;
    let [head, block] = children(&decl, [K::TypeExpression, K::IndentedStatementBlock])?;
    let owner = parameter(&one(&head, K::TypeApplyArgument)?)?;
    let (out, members) = roles::members(acts::statements(&block))?;
    let out = out.ok_or_else(|| unsupported(&block))?;
    let [(pat, None), defaults @ ..] = members.as_slice() else {
        return Err(unsupported(&decl));
    };
    let mut forwards = HashMap::new();
    for (default, body) in defaults {
        let body = body.as_ref().ok_or_else(|| unsupported(default))?;
        let (label, target) = forwarding_member(&owner, default, body)?;
        if label == "fold" || forwards.insert(label.clone(), target).is_some() {
            return Err(error(default, Cause::Duplicate(label)));
        }
    }
    let [this, field, ann] = children(
        pat,
        [
            K::IdentifierPattern,
            K::PatternFieldTail,
            K::PatternTypeAnnotation,
        ],
    )?;
    let sig = one(&ann, K::TypeExpression)?;
    let arg = one(&one(&sig, K::TypeArrowTail)?, K::TypeExpression)?;
    let [group, ret] = children(&arg, [K::ParenthesizedTypeGroup, K::TypeArrowTail])?;
    let callback = one(&group, K::TypeExpression)?;
    let next = one(&one(&callback, K::TypeArrowTail)?, K::TypeExpression)?;
    let [row, last] = children(&next, [K::BracketRow, K::TypeArrowTail])?;
    let effect = acts::variable(&one(&row, K::TypeExpression)?)?;
    let acc = acts::variable(&sig)?;
    if identifier(&head)? != "Fold"
        || identifier(&out)? != "item"
        || out.first_child().is_some()
        || owner.strip_prefix('\'') != Some(&identifier(&this)?)
        || identifier(&field)? != "fold"
        || identifier(&next)? != "item"
        || acc != acts::variable(&callback)?
        || acc == owner
        || effect == acc
        || effect == owner
    {
        return Err(unsupported(&decl));
    }
    for end in [last, ret] {
        let result = one(&end, K::TypeExpression)?;
        let row = one(&result, K::BracketRow)?;
        if acts::variable(&result)? != acc
            || acts::variable(&one(&row, K::TypeExpression)?)? != effect
        {
            return Err(unsupported(&result));
        }
    }
    Ok(forwards)
}

// Only a direct call to a qualified library function with the unchanged
// receiver can share the target's scheme and implementation.
fn forwarding_member(owner: &str, default: &Node, body: &Node) -> Check<(String, String)> {
    let [receiver, label, annotation] = children(
        default,
        [
            K::IdentifierPattern,
            K::PatternFieldTail,
            K::PatternTypeAnnotation,
        ],
    )?;
    let result = one(&annotation, K::TypeExpression)?;

    let body = strip(body)?;
    let mut parts = body.children().collect::<Vec<_>>().into_iter();
    let mut path = identifier(
        &parts
            .next()
            .filter(|n| n.kind() == K::IdentifierExpression)
            .ok_or_else(|| unsupported(&body))?,
    )?;
    let arg = parts
        .next_back()
        .filter(|n| n.kind() == K::MlArgument)
        .ok_or_else(|| unsupported(&body))?;
    let value = one(&one(&arg, K::OperatorChain)?, K::IdentifierExpression)?;
    for tail in parts {
        if tail.kind() != K::PathTail {
            return Err(unsupported(&tail));
        }
        path.push_str("::");
        path.push_str(&identifier(&tail)?);
    }
    if owner.strip_prefix('\'') != Some(&identifier(&receiver)?)
        || identifier(&value)? != identifier(&receiver)?
    {
        return Err(unsupported(default));
    }
    let name = identifier(&label)?;
    if name == "map" {
        let [group, arrow] = children(&result, [K::ParenthesizedTypeGroup, K::TypeArrowTail])?;
        let callback = one(&group, K::TypeExpression)?;
        let reply = one(&one(&callback, K::TypeArrowTail)?, K::TypeExpression)?;
        let output = one(&arrow, K::TypeExpression)?;
        let [row, arg] = children(&output, [K::BracketRow, K::TypeApplyArgument])?;
        let effect = acts::variable(&one(&row, K::TypeExpression)?)?;
        let item = acts::variable(&reply)?;
        if path != "std::data::list::map_fold"
            || identifier(&callback)? != "item"
            || identifier(&output)? != "list"
            || parameter(&arg)? != item
            || item == owner
            || effect == item
            || effect == owner
            || acts::variable(&one(&one(&reply, K::BracketRow)?, K::TypeExpression)?)? != effect
        {
            return Err(unsupported(default));
        }
    } else {
        let grant = identifier(&one(&one(&result, K::BracketRow)?, K::TypeExpression)?)?;
        if identifier(&result)? != "item" || path.rsplit("::").nth(1) != Some(grant.as_str()) {
            return Err(unsupported(default));
        }
    }
    Ok((name, path))
}
