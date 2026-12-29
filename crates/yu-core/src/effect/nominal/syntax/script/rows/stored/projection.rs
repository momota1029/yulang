//! A fresh field is observed through one arrow. An indistinguishable
//! sibling demand may use the same input as an existential witness.
//! Keep the original role sites, all output ports and every row request.
//! See StoredReplay.Projection.solution_iff and uses_iff.
use super::super::super::product as syntax;
use super::*;

fn fixed(layout: &Layout) -> bool {
    !layout.auto
        && !layout.open
        && layout.spread.is_none()
        && layout.sources.is_empty()
        && layout.optional.is_empty()
}

// Only the field's own input and associated answer may be observed.
// A reference to another field's argument would make it visible too.
fn local(ty: &Ty, input: Id, item: Id) -> bool {
    match ty {
        Ty::Output(ids, _) => ids.iter().all(|&i| i == item || i == input),
        Ty::Product(parts, layout) if fixed(layout) => {
            parts.values().all(|t| local(t, input, item))
        }
        _ => false,
    }
}

fn local_row(row: &ArrowRows, receiver: Id, owners: &HashMap<Id, Id>) -> bool {
    row.arguments.is_empty()
        && row.replay.is_none()
        && row.families.is_empty()
        && row.packets.is_empty()
        && row.suffixes.is_empty()
        && row.repeated.is_empty()
        && row.output_record_presence.is_none()
        && !row.named_input
        && row.last.is_none()
        && row.result.iter().all(|a| {
            let Atom::Return(r, _, removed, None) = a else {
                return false;
            };
            removed.is_empty() && owners.get(r) == Some(&receiver)
        })
}

// A direct field is known before graph construction. For a product
// passed as a whole we do not identify any receivers at this point.
pub(in super::super) enum Exposure<'a> {
    Direct(Id, &'a Arc<attached::MemberSite>),
    Deferred,
}

type Answers<'a> = HashMap<Id, (Id, &'a Arc<attached::MemberSite>)>;

fn independent<'a>(ty: &Ty, requests: &mut Answers<'a>, effects: &HashMap<Id, Id>) -> bool {
    match ty {
        Ty::Product(fields, layout) if fixed(layout) => fields
            .values()
            .all(|child| independent(child, requests, effects)),
        Ty::Output(ids, _) => ids.is_empty(),
        Ty::Arrow(arg, row, out) => {
            let Ty::Input(x, None) = arg.as_ref() else {
                return false;
            };
            let Some((item, _)) = requests.remove(x) else {
                return false;
            };
            local(out, *x, item) && local_row(row, *x, effects)
        }
        _ => false,
    }
}

impl Scheme {
    pub(in super::super) fn projection_witness(&self, site: Option<&Node>) -> Option<Exposure<'_>> {
        if self.elements.len() < 2
            || self.saved.is_none()
            || self.captures.is_some()
            || self.stored.is_some()
            || !self.weak_names.is_empty()
            || self.has_origins
            || !self.error_lifts.is_empty()
            || !self.pure_rows.is_empty()
            || !self.demands.is_empty()
            || !self.displays.is_empty()
            || !self.orders.is_empty()
            || !self.arithmetic.is_empty()
            || self.template.is_some()
            || self.value_record_presence.is_some()
            || !self.fresh_callbacks.is_empty()
            || !self.scalar_bindings.is_empty()
            || !self.callback_sources.is_empty()
        {
            return None;
        }
        let Ty::Product(fields, layout) = &self.ty else {
            return None;
        };
        let head = site.filter(|s| s.kind() == K::IdentifierExpression)?;
        if !fixed(layout) {
            return None;
        }
        let first = self.elements.iter().next()?.key.as_ref()?;
        let role = first.declaration.as_ref()?;
        role.unary.as_ref()?;
        let method = &first.member.as_ref()?.name;
        // Signature identity includes the entire visible impl table.
        // Selection uses the signature, method name and receiver.
        // Each occurrence keeps its own span and target for dispatch.
        // A shared variable, extra bound, or different role may remove
        // the witness, so fall back to an ordinary fresh substitution.
        let mut requests = HashMap::new();
        let mut variables = HashSet::new();
        let mut effects = HashMap::new();
        for d in self.elements.iter() {
            let &[x] = d.inputs.as_slice() else {
                return None;
            };
            let k = d.key.as_ref()?;
            let member = k.member.as_ref()?;
            if d.lower != Bound::NEVER
                || d.upper.is_some()
                || d.receiver.is_some()
                || !Arc::ptr_eq(k.declaration.as_ref()?, role)
                || &member.name != method
                || k.lower != Bound::NEVER
                || k.collection
                || k.explicit
                || !k.consumed.is_empty()
                || k.nominal.is_some()
                || k.vars != [x]
                || !variables.insert(x)
                || !variables.insert(d.item)
                || !k
                    .rows
                    .iter()
                    .map(|v| v.0)
                    .eq(first.rows.iter().map(|v| v.0))
                || !k.rows.iter().all(|v| effects.insert(v.1, x).is_none())
            {
                return None;
            }
            requests.insert(x, (d.item, member));
        }
        let direct = (|| {
            let tail = head.next_sibling().filter(|s| s.kind() == K::FieldTail)?;
            let field = match syntax::index(&tail) {
                Some(i) => Field::Index(i),
                None => Field::Name(identifier(&tail).ok()?),
            };
            let Ty::Arrow(arg, ..) = fields.get(&field)? else {
                return None;
            };
            let Ty::Input(x, None) = arg.as_ref() else {
                return None;
            };
            Some(Exposure::Direct(*x, requests.get(x)?.1))
        })();
        // Every arrow owns exactly one request. Reject references to
        // sibling inputs, answers and rows even under nested products.
        if !independent(&self.ty, &mut requests, &effects) || !requests.is_empty() {
            return None;
        }
        Some(direct.unwrap_or(Exposure::Deferred))
    }
}
