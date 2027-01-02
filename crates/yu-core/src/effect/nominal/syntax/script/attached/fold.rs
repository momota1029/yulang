//! §6.2. Check projected Fold dictionaries before specializing a call.
//! The seed and callback are rigid. Traversal order belongs to the
//! implementation, including repeated or omitted projections.
use super::super::super::expressions::strip;
use super::*;

pub(super) struct Plan {
    identity: usize,
    fields: Option<Rc<[String]>>,
    item: Option<Item>,
}

/// Store positions rather than source nodes in the inferred receiver.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) enum FoldType {
    Column(Column),
    Tuple(Vec<Self>),
    List(Box<Self>),
}

#[derive(Clone)]
pub(in super::super) struct Traversal {
    pub owner: String,
    pub binding: Node,
    pub names: [String; 3],
    pub expr: Node,
    pub item: Arc<FoldType>,
    pub position: Option<usize>,
}

impl FoldType {
    fn read(catalog: &Catalog, ty: &Node, vars: &HashMap<String, usize>) -> Check<Self> {
        if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
            let mut items = group
                .children()
                .map(|t| Self::read(catalog, &t, vars))
                .collect::<Check<Vec<_>>>()?;
            return match items.len() {
                0 => Err(unsupported(ty)),
                1 => Ok(items.remove(0)),
                _ => Ok(Self::Tuple(items)),
            };
        }
        if identifier(ty).is_ok_and(|s| s == "list")
            && let Ok(arg) = one(ty, K::TypeApplyArgument)
        {
            return Ok(Self::List(Box::new(Self::read(
                catalog,
                &one(&arg, K::TypeExpression)?,
                vars,
            )?)));
        }
        let col = match result_type(&catalog.aliases, ty)? {
            ResultType::Param(name) => Column::Parameter(
                *vars
                    .get(&name)
                    .ok_or_else(|| error(ty, Cause::Unknown(name.clone())))?,
            ),
            ResultType::Atom(base) => Column::Fixed(base),
        };
        Ok(Self::Column(col))
    }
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
    pub(in super::super) fn fold_default(&self, name: &str, site: &Node) -> Option<&'lib str> {
        if !self.attached.fold || self.attached.has(name, site) {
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

    pub(in super::super) fn fold_method(&self, name: &str, site: &Node) -> bool {
        name == "fold" && self.fold && !self.has(name, site)
    }

    pub(in super::super) fn fold_item(&self, owner: &str) -> Option<(usize, &Item)> {
        let plan = self.traversals.get(owner)?.as_ref()?;
        Some((plan.identity, plan.item.as_ref()?))
    }

    pub(in super::super) fn traversal_fields(&self, name: &str) -> Option<Rc<[String]>> {
        self.traversals.get(name)?.as_ref()?.fields.clone()
    }

    pub(in super::super) fn projections(&self, name: &str, site: &Node) -> Check<Rc<[String]>> {
        self.traversals
            .get(name)
            .ok_or_else(|| error(site, Cause::Unknown("Fold".into())))?
            .as_ref()
            .and_then(|plan| plan.fields.clone())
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
        let item = FoldType::read(self, &ty, vars)?;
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
        let order = Self::projection_order(body, this, seed, step).ok();
        let identity = self.traversals.len();
        let (order, port) = if let Some(projections) = order {
            let mut order = Vec::new();
            for field in projections {
                let key = identifier(&field)?;
                let actual = fields
                    .types
                    .get(&key)
                    .ok_or_else(|| error(&field, Cause::Unknown(key.clone())))?;
                if FoldType::read(self, actual, &fields.vars)? != item {
                    return Err(mismatch(&field));
                }
                order.push(key);
            }
            let port = match item {
                FoldType::Column(Column::Fixed(base)) if fields.vars.is_empty() => {
                    Some(Item::Fixed(base))
                }
                FoldType::Column(Column::Parameter(_))
                    if fields.vars.len() == 1
                        && fields.ordered.iter().all(|(key, t)| {
                            t.is_some() || fields.types[key].first_child().is_none()
                        }) =>
                {
                    Some(Item::Parameter(
                        fields
                            .ordered
                            .iter()
                            .filter(|(_, ty)| ty.is_none())
                            .map(|(name, _)| name.clone())
                            .collect(),
                    ))
                }
                _ => None,
            };
            (Some(order.into()), port)
        } else {
            let binding = pat
                .ancestors()
                .find(|n| n.kind() == K::BindingStatement)
                .ok_or_else(|| unsupported(pat))?;
            self.fold_bodies.push(Traversal {
                owner: owner.to_owned(),
                binding,
                expr: body.clone(),
                names: [this.clone(), seed.clone(), step.clone()],
                item: Arc::new(item.clone()),
                position: None,
            });
            (None, None)
        };
        let layout = self
            .layouts
            .get_mut(owner)
            .ok_or_else(|| unsupported(block))?;
        Arc::make_mut(layout).fold =
            (port.is_none() && !self.traversals.contains_key(owner)).then(|| Arc::new(item));
        self.traversals
            .entry(owner.into())
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Plan {
                identity,
                fields: order,
                item: port,
            }));
        Ok(())
    }

    pub(in super::super) fn ambiguous_fold(&self, name: &str) -> bool {
        self.traversals.get(name).is_some_and(Option::is_none)
    }

    // This is only an optimization test. On failure the ordinary function
    // checker still validates the complete implementation, even if unused.
    fn projection_order(
        body: &Node,
        this: &String,
        seed: &String,
        step: &String,
    ) -> Check<Vec<Node>> {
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
                // Each stage can supply one argument by juxtaposition or
                // by a single-argument call, as in f(f z p.x) p.y.
                [a, b]
                    if matches!(a.kind(), K::MlArgument | K::CallTail)
                        && matches!(
                            b.kind(),
                            K::MlArgument | K::CallTail | K::ColonApplicationTail
                        ) =>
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
            identifier(&field)?;
            order.push(field);
            chain = strip(&previous)?;
        }
        order.reverse();
        Ok(order)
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
    if name == "sum" {
        if path != "std::data::list::sum"
            || identifier(&result)? != "item"
            || result.first_child().is_some()
        {
            return Err(unsupported(default));
        }
    } else if matches!(name.as_str(), "map" | "filter" | "find" | "find_index") {
        let [group, arrow] = children(&result, [K::ParenthesizedTypeGroup, K::TypeArrowTail])?;
        let callback = one(&group, K::TypeExpression)?;
        let reply = one(&one(&callback, K::TypeArrowTail)?, K::TypeExpression)?;
        let output = one(&arrow, K::TypeExpression)?;
        let [row, arg] = children(&output, [K::BracketRow, K::TypeApplyArgument])?;
        let effect = acts::variable(&one(&row, K::TypeExpression)?)?;
        let valid = if name == "map" {
            let item = acts::variable(&reply)?;
            path == "std::data::list::map_fold"
                && identifier(&output)? == "list"
                && parameter(&arg)? == item
                && item != owner
                && effect != item
        } else {
            let item = one(&arg, K::TypeExpression)?;
            let (target, outer, inner) = match name.as_str() {
                "filter" => ("std::data::list::filter_fold", "list", "item"),
                "find" => ("std::data::list::find", "opt", "item"),
                "find_index" => ("std::data::list::find_index", "opt", "int"),
                _ => unreachable!(),
            };
            path == target
                && identifier(&reply)? == "bool"
                && identifier(&output)? == outer
                && identifier(&item)? == inner
                && item.first_child().is_none()
        };
        if !valid
            || identifier(&callback)? != "item"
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
