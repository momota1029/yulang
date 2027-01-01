//! Only the same build can read this format. Rowan nodes themselves
//! belong to a particular thread. Locate them within the current roots.
use super::*;

#[derive(Serialize, Deserialize)]
pub(super) struct Site {
    module: usize,
    range: rowan::TextRange,
    kind: u16,
}

impl Site {
    pub(super) fn save(key: &Context, node: &Node) -> Option<Self> {
        let root = node.ancestors().last()?;
        let site = Self {
            module: key.programs.iter().position(|(_, n)| *n == root)?,
            range: node.text_range(),
            kind: node.kind() as u16,
        };
        // A nonempty range overlaps exactly one child of every
        // strict ancestor. The decoder can only stop too soon at an
        // ancestor of the same range and kind. Empty sites can also
        // coincide with siblings, so keep the actual lookup for them.
        if site.range.is_empty() {
            return (site.read(key)? == *node).then_some(site);
        }
        let unique = !node
            .ancestors()
            .skip(1)
            .take_while(|n| n.text_range() == site.range)
            .any(|n| n.kind() == node.kind());
        debug_assert_eq!(unique, site.read(key).as_ref() == Some(node));
        unique.then_some(site)
    }

    pub(super) fn read(&self, key: &Context) -> Option<Node> {
        let root = &key.programs.get(self.module)?.1;
        let mut node = root.clone();
        loop {
            if node.text_range() == self.range && node.kind() as u16 == self.kind {
                return Some(node);
            }
            node = node.child_or_token_at_range(self.range)?.into_node()?;
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Local {
    head: Site,
    position: Option<usize>,
    functions: Vec<Function>,
}

#[derive(Serialize, Deserialize)]
struct Function {
    recursive: bool,
    inferred: Option<Arc<Scheme>>,
    lifted: Option<Arc<Scheme>>,
}

impl Local {
    fn save(key: &Context, site: &Node, group: &bindings::Group) -> Option<Self> {
        let position = group.functions.first()?.1.row_definition()?.position;
        let functions = group
            .functions
            .iter()
            .map(|(_, value)| {
                let f = value.row_definition()?;
                (f.position == position).then(|| Function {
                    recursive: f.recursive.get(),
                    inferred: f.inferred.get().cloned(),
                    lifted: f.lifted.get().cloned(),
                })
            })
            .collect::<Option<_>>()?;
        Some(Self {
            head: Site::save(key, site)?,
            position,
            functions,
        })
    }

    fn read(&self, d: &Driver<'_>, key: &Context) -> Option<(Node, Rc<bindings::Group>)> {
        let site = self.head.read(key)?;
        let group = bindings::Group::read(d, self.position, &site).ok()?;
        if group.functions.len() != self.functions.len() {
            return None;
        }
        for ((_, value), saved) in group.functions.iter().zip(&self.functions) {
            let f = value.row_definition()?;
            f.recursive.set(saved.recursive);
            if let Some(s) = &saved.inferred {
                f.inferred.set(s.clone()).ok()?;
            }
            if let Some(s) = &saved.lifted {
                f.lifted.set(s.clone()).ok()?;
            }
        }
        Some((site, group))
    }
}

// Exhaustive like Decisions::copy_sites. Forbid choices retaining live
// result values and user casts instead of transporting them across runs.
macro_rules! plans {
    (maps: $($map:ident: $ty:ty),*; sets: $($set:ident),*) => {
        #[derive(Serialize, Deserialize)]
        pub(super) struct Plans {
            groups: Vec<Local>,
            references: Vec<(Site, u64)>,
            $($map: Vec<(Site, $ty)>,)*
            $($set: Vec<Site>,)*
        }

        impl Plans {
            pub(super) fn save(key: &Context, plans: &Decisions) -> Option<Self> {
                let Decisions { construction_casts, result_members, local_groups,
                    reference_keys, $($map,)* $($set,)* } = plans;
                if !construction_casts.is_empty() || !result_members.is_empty() {
                    return None;
                }
                let save = |n: &Node| Site::save(key, n);
                Some(Self {
                    groups: local_groups.iter().map(|(n,g)|Local::save(key,n,g)).collect::<Option<_>>()?,
                    references: reference_keys.borrow().iter().map(|(n,v)| Some((save(n)?,*v))).collect::<Option<_>>()?,
                    $($map: $map.iter().map(|(n,v)| Some((save(n)?, v.clone()))).collect::<Option<_>>()?,)*
                    $($set: $set.iter().map(save).collect::<Option<_>>()?,)*
                })
            }

            pub(super) fn read(&self, d: &Driver<'_>, key: &Context) -> Option<Decisions> {
                Some(Decisions {
                    local_groups: self.groups.iter().map(|g|g.read(d, key)).collect::<Option<_>>()?,
                    reference_keys: RefCell::new(self.references.iter().map(|(n,v)| Some((n.read(key)?, *v))).collect::<Option<_>>()?),
                    $($map: self.$map.iter().map(|(n,v)| Some((n.read(key)?,v.clone()))).collect::<Option<_>>()?,)*
                    $($set: self.$set.iter().map(|n| n.read(key)).collect::<Option<_>>()?,)*
                    ..Decisions::default()
                })
            }
        }
    }
}

plans! {
    maps: call_plans: bool, enum_lists: usize, top_lists: AnyPosition,
        top_cells: Rc<ItemCenter>, float_cells: bool, column_plans: ColumnPlan,
        buffered_plans: bool, method_plans: usize, representations: Base,
        fixed_roles: Rc<HashMap<usize, Base>>, representation_calls: Received,
        callback_inputs: Rc<Expected>, receiver_plans: Arc<str>,
        numbers: arithmetic::Plan, lambdas: Arc<graph::representations::Bindings>;
    sets: field_checks, reference_checks, binding_arrows, display_plans,
        keyed_plans, operand_plans
}
