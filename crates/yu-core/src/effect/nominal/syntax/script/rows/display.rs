//! §7. Names belong to a single public type. Never print a port number,
//! operation index, or the coordinates of a hygiene boundary.
use super::*;
use std::{collections::HashSet, fmt};
mod constructors;
mod families;
mod replies;
#[cfg(test)]
mod witness;

pub(super) fn local(value: &Ty) -> String {
    let mut names = Names::default();
    names.observe(value);
    names.ty(value)
}

pub(super) fn selected(receiver: &Ty, result: &Ty) -> String {
    let mut names = Names::default();
    names.observe(receiver);
    names.observe(result);
    let receiver = names.ty(receiver);
    format!("{}\nReceiver: {receiver}", names.ty(result))
}

impl Scheme {
    fn display_names(&self) -> Names {
        let mut names = Names {
            weak: self.stored.is_some(),
            binding: !matches!(self.ty, Ty::Arrow(..)),
            weak_names: self.weak_names.clone(),
            parameters: self.has_origins.then(HashSet::new),
            ..Names::default()
        };
        self.observe_scheme(&mut names);
        for r in self.result_requirements.iter().flat_map(|r| r.iter()) {
            names.observe(&r.result);
        }
        for demand in &self.displays {
            names.observe(&demand.receiver);
        }
        for demand in &self.arithmetic {
            if demand.derived() {
                names.derived.insert(demand.carrier);
            }
            names.live.extend(&demand.inputs);
            for ty in &demand.structures {
                names.observe(ty);
            }
            if let Some((out, _)) = demand.output {
                names.live.insert(out);
                if let Some(public) = &mut names.parameters {
                    public.insert(out);
                }
            }
        }
        // For a plain binary method whose arguments only appear
        // together in the result, name their common carrier once.
        // Keep the two variables in e.g. (x + y, x).
        if self.elements.is_empty()
            && self.displays.is_empty()
            && self.result_requirements.is_none()
        {
            for d in &self.arithmetic {
                if d.inputs.len() > 1
                    && common_carrier(&self.ty, &d.inputs)
                    && self
                        .arithmetic
                        .iter()
                        .all(|r| together(&r.inputs, &d.inputs))
                {
                    for &v in &d.inputs[1..] {
                        names.aliases.insert(v, d.inputs[0]);
                    }
                }
            }
        }
        for demand in self.elements.iter() {
            if let Some(ty) = &demand.receiver {
                names.observe(ty);
            }
            names.live.extend(&demand.inputs);
            if let Some(key) = &demand.key {
                names.live.extend(&key.vars);
                for group in key.rows.chunk_by(|a, b| a.0 == b.0) {
                    for &(_, id) in &group[1..] {
                        names.cooccur.insert(id, group[0].1);
                    }
                }
            }
            if let Some(ItemBound::Views(views)) = &demand.upper {
                for view in views {
                    names.observe(view);
                }
            }
            if let Some(ItemBound::Nominal(h)) = &demand.upper {
                names.nominals.insert(demand.item, h.name.clone());
            }
            names.live.insert(demand.item);
            if let Some(public) = &mut names.parameters {
                public.insert(demand.item);
            }
        }
        // A negative leaf used only as an associated argument has
        // exactly the upper bound named by the dictionary projection.
        for demand in self.elements.iter() {
            if let Some(key) = &demand.key {
                for (actual, invariant) in &key.consumed {
                    let actual = match actual.as_ref() {
                        Ty::List(_, element, _, _) if *invariant => element.as_ref(),
                        ty => ty,
                    };
                    if let Ty::Output(vars, Bound::NEVER) = actual {
                        for &id in vars {
                            if names.live.insert(id) || *invariant {
                                names.aliases.insert(id, demand.item);
                            } else {
                                names.aliases.remove(&id);
                            }
                        }
                    }
                }
            }
        }
        names
    }

    /// The editor attaches a domain only to a simple argument, never to
    /// one field of a destructuring pattern. Use the public variable names.
    pub(in super::super) fn domains(&self) -> Vec<String> {
        let mut names = self.display_names();
        let mut ty = &self.ty;
        let mut domains = Vec::new();
        while let Ty::Arrow(input, row, result) = ty {
            let checked = names.ty(input);
            domains.push(
                self.higher
                    .as_ref()
                    .and_then(|h| h.show.get(domains.len()))
                    .cloned()
                    .flatten()
                    .unwrap_or(checked),
            );
            names.row(row);
            ty = result;
        }
        domains
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = self.display_names();
        if let Some(h) = &self.higher {
            let mut ty = &self.ty;
            for written in &h.show[..h.inputs.len()] {
                let Ty::Arrow(input, effects, result) = ty else {
                    break;
                };
                let inferred = names.ty(input);
                let input = written.as_ref().unwrap_or(&inferred);
                write!(f, "{input} -> {}", names.row(effects))?;
                ty = result;
            }
            let result = names.ty(ty);
            f.write_str(h.show.last().and_then(Option::as_ref).unwrap_or(&result))?;
        } else {
            f.write_str(
                &names.ty_with_record_view(&self.ty, self.value_record_presence.as_deref()),
            )?;
        }
        let mut projected = HashSet::new();
        for (i, demand) in self.elements.iter().enumerate() {
            f.write_str(if i == 0 { " where " } else { ", " })?;
            let receiver = match demand.receiver.as_deref() {
                Some(t) => names.ty(t),
                None => names.ty(&Ty::Output(demand.inputs.clone(), demand.lower)),
            };
            let mut has_value = true;
            if let Some(key) = &demand.key {
                let arg = key.nominal.as_ref().map_or_else(
                    || names.ty(&Ty::Output(key.vars.clone(), key.lower)),
                    |h| h.name.to_string(),
                );
                let arg = if key.collection {
                    format!("{arg} {}", names.ty(&Ty::Input(demand.item, None)))
                } else {
                    arg
                };
                let (role, output) = key
                    .declaration
                    .as_ref()
                    .map_or(("Index", Some("value")), |d| {
                        (d.name.as_str(), d.output.as_deref())
                    });
                if key
                    .declaration
                    .as_ref()
                    .is_some_and(|role| role.unary.is_some())
                {
                    write!(f, "{receiver}: {role}")?;
                    if output.is_none() && key.rows.is_empty() {
                        continue;
                    }
                    f.write_str("(")?;
                } else if demand.receiver.as_deref().is_some_and(|t| match t {
                    Ty::Enum(h, _) => h.layout.as_ref().is_some_and(|l| l.arity > 0),
                    Ty::Packed(t) => t.head().layout.as_ref().is_some_and(|l| l.arity > 0),
                    _ => false,
                }) {
                    write!(f, "{role}({receiver}, {arg}")?;
                } else {
                    write!(f, "{receiver}: {role}({arg}")?;
                }
                if key.declaration.as_ref().is_none_or(|r| r.unary.is_none())
                    && (output.is_some() || !key.rows.is_empty())
                {
                    f.write_str(", ")?;
                }
                has_value = output.is_some();
                if let Some(output) = output {
                    write!(f, "{output} = ")?;
                }
            } else {
                write!(f, "{receiver}: Fold(item = ")?;
            }
            if has_value {
                f.write_str(&names.associated(demand))?;
            }
            if let Some(key) = &demand.key
                && let Some(role) = &key.declaration
            {
                for (i, group) in key.rows.chunk_by(|a, b| a.0 == b.0).enumerate() {
                    let (slot, id) = group[0];
                    if has_value || i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{} = {}", role.rows[slot], names.tail(id))?;
                }
            }
            f.write_str(")")?;
            if let Some(key) = &demand.key
                && let Some(role) = &key.declaration
                && let Some(p) = &role.projection
                && projected.insert((p, demand.item))
            {
                let result = names.associated(demand);
                write!(f, ", {receiver}: {}({} = {result})", p.parent, p.field)?;
            }
        }
        for (i, d) in self.arithmetic.iter().enumerate() {
            f.write_str(if i == 0 && self.elements.is_empty() {
                " where "
            } else {
                ", "
            })?;
            let receiver = Ty::Output(d.inputs.clone(), d.lower);
            let text = arithmetic_receiver(&mut names, &receiver, &d.structures);
            write!(f, "{text}: {}", d.op.role())?;
            if let Some((out, upper)) = d.output {
                write!(f, "(out = {})", names.ty(&Ty::Input(out, upper)))?;
            }
        }
        for (i, demand) in self.displays.iter().enumerate() {
            f.write_str(
                if i == 0 && self.elements.is_empty() && self.arithmetic.is_empty() {
                    " where "
                } else {
                    ", "
                },
            )?;
            write!(f, "{}: {}", names.ty(&demand.receiver), demand.role.role())?;
        }
        for (i, r) in self
            .result_requirements
            .iter()
            .flat_map(|r| r.iter())
            .enumerate()
        {
            f.write_str(
                if i == 0
                    && self.elements.is_empty()
                    && self.arithmetic.is_empty()
                    && self.displays.is_empty()
                {
                    " where "
                } else {
                    ", "
                },
            )?;
            let role = r.signature.name.split("::").next().unwrap();
            write!(f, "{}: {}", names.ty(&r.result), role)?;
        }
        Ok(())
    }
}

fn arithmetic_receiver(names: &mut Names, value: &Ty, parts: &[Ty]) -> String {
    let mut terms = Vec::new();
    if !matches!(value, Ty::Output(vars, Bound::NEVER) if vars.is_empty()) {
        terms.push(names.ty(value));
    }
    terms.extend(parts.iter().map(|part| names.ty(part)));
    union(terms)
}

fn union(mut terms: Vec<String>) -> String {
    let mut seen = HashSet::new();
    terms.retain(|part| seen.insert(part.clone()));
    if terms.len() == 1 {
        terms.pop().unwrap()
    } else {
        format!("({})", terms.join(" | "))
    }
}

fn common_carrier(mut t: &Ty, inputs: &[Id]) -> bool {
    let mut count = 0;
    while let Ty::Arrow(arg, _, tail) = t {
        let Ty::Input(i, upper) = arg.as_ref() else {
            return false;
        };
        if inputs.binary_search(i).is_ok() {
            if upper.is_some() {
                return false;
            }
            count += 1;
        }
        t = tail;
    }
    count == inputs.len() && matches!(t, Ty::Output(ids,_) if together(ids, inputs))
}

fn together(ids: &[Id], inputs: &[Id]) -> bool {
    inputs.iter().all(|i| ids.binary_search(i).is_err())
        || inputs.iter().all(|i| ids.binary_search(i).is_ok())
}

#[derive(Default)]
struct Names {
    binding: bool,
    weak: bool,
    weak_names: Box<[Id]>,
    multiple_replies: bool,
    aliases: HashMap<Id, Id>,
    nominals: HashMap<Id, Arc<str>>,
    derived: HashSet<Id>,
    live: HashSet<Id>,
    parameters: Option<HashSet<Id>>,
    heads: HashMap<Id, String>,
    values: HashMap<Id, String>,
    tails: HashMap<Id, String>,
    consumers: HashSet<Id>,
    inputs: HashSet<Id>,
    arguments: HashSet<Id>,
    uses: HashMap<Id, Vec<usize>>,
    alternatives: HashSet<Id>,
    site: usize,
    packet_visits: usize,
    pure: HashSet<Id>,
    cooccur: HashMap<Id, Id>,
    residual: HashMap<Id, bool>,
    next: [usize; 3],
}

fn symbol_fields(ty: &Ty) -> Option<&Product<Ty>> {
    let Ty::Enum(head, item) = ty else {
        return None;
    };
    if head.owner != Nominal::Symbols {
        return None;
    }
    let Ty::Arrow(table, _, _) = item.as_ref() else {
        return None;
    };
    let Ty::Product(fields, _) = table.as_ref() else {
        return None;
    };
    Some(fields)
}

impl Names {
    fn observe_arrows(&mut self, mut t: &Ty) {
        // A computation can wait for later arguments. Follow the curried
        // result arrows, starting a fresh scope for callbacks and fields.
        let mut grants = HashMap::new();
        while let Ty::Arrow(a, row, b) = t {
            self.observe_families(&row.families);
            for packet in &row.packets {
                self.observe_families(&packet.sites);
            }
            self.site += 1;
            if let [(_, first), rest @ ..] = &*row.arguments
                && rest.iter().any(|(_, g)| g != first)
            {
                self.alternatives
                    .extend(row.arguments.iter().map(|(id, _)| *id));
            }
            for (i, grant) in &row.arguments {
                if row.arguments.len() > 1 {
                    self.uses.entry(*i).or_default().push(self.site);
                }
                self.arguments.insert(*i);
                if !grant.keys.is_empty() {
                    grants.insert(*i, grant.keys.as_ref());
                }
            }
            self.site += 1;
            for atom in &row.result {
                if let Atom::Return(i, ..) = atom {
                    if let Some(uses) = self.uses.get_mut(i) {
                        uses.push(self.site);
                    }
                    self.residual
                        .entry(*i)
                        .and_modify(|unique| *unique = false)
                        .or_insert_with(|| {
                            matches!(atom, Atom::Return(_, Transport::Call, removed, None)
                                if grants.get(i) == Some(&removed.as_slice()))
                        });
                }
                if let Atom::Import(i, _, args) = atom
                    && !args.is_empty()
                {
                    self.consumers.insert(*i);
                    self.inputs.extend(args);
                }
            }
            self.observe(a);
            t = b;
        }
        self.observe(t);
    }

    fn observe(&mut self, t: &Ty) {
        match t {
            Ty::Arrow(..) => self.observe_arrows(t),
            Ty::Top => (),
            Ty::Output(ids, _) => self.live.extend(ids),
            Ty::Packed(_) => (),
            Ty::Enum(head, item) => {
                // Input and output ports of one nominal parameter are
                // distinct in the constraint graph. The negative port
                // of a returned value does not introduce a caller input.
                if let Some(layout) = &head.layout
                    && let Ty::Product(args, _) = item.as_ref()
                {
                    for (slot, ty) in args.values().enumerate() {
                        if layout.stores_input(slot)
                            && let Ty::Arrow(input, _, output) = ty
                            && let (Ty::Input(id, _), Ty::Output(vars, b)) =
                                (input.as_ref(), output.as_ref())
                            && vars.contains(id)
                            && (*b != Bound::NEVER || vars.len() > 1)
                        {
                            self.derived.insert(*id);
                        }
                    }
                }
                self.observe(item);
            }
            Ty::List(center, item, _, _) => {
                if let Some(public) = &mut self.parameters {
                    public.insert(*center);
                }
                self.observe(item);
            }
            Ty::Union(parts) => {
                for part in parts {
                    self.observe(part);
                }
            }
            Ty::Product(fields, _) => {
                for item in fields.values() {
                    self.observe(item);
                }
            }
            Ty::Input(i, _) => {
                if let Some(public) = &mut self.parameters {
                    public.insert(*i);
                }
            }
        }
    }

    fn value(&mut self, i: Id) -> String {
        self.value_name(i, false)
    }
    fn value_name(&mut self, i: Id, suspended: bool) -> String {
        let i = self.aliases.get(&i).copied().unwrap_or(i);
        if let Some(name) = self.nominals.get(&i) {
            return name.to_string();
        }
        if let Some(name) = self.values.get(&i) {
            return name.clone();
        }
        let name = self.fresh(suspended || self.weak || self.weak_names.binary_search(&i).is_ok());
        self.values.insert(i, name.clone());
        name
    }

    fn fresh(&self, weak: bool) -> String {
        let n = self.heads.len() + self.values.len();
        let letters: &[u8] = match (self.consumers.is_empty(), self.arguments.is_empty()) {
            (true, true) => b"abcdfghijklmnopqrstuvwxyz",
            (false, true) => b"abcfghijklmnopqrstuvwxyz",
            (true, false) => b"abcdfghijklmnopqstuvwxyz",
            (false, false) => b"abcfghijklmnopqstuvwxyz",
        };
        let letter = letters[n % letters.len()] as char;
        let mark = if weak { "_" } else { "" };
        if n < letters.len() {
            format!("'{mark}{letter}")
        } else {
            format!("'{mark}{letter}{}", n / letters.len())
        }
    }

    fn tail(&mut self, i: Id) -> String {
        let i = self.cooccur.get(&i).copied().unwrap_or(i);
        self.tails
            .entry(i)
            .or_insert_with(|| {
                let kind = if self.arguments.contains(&i) && !self.alternatives.contains(&i) {
                    2
                } else {
                    usize::from(self.consumers.contains(&i) && !self.inputs.contains(&i))
                };
                Self::tail_name(&mut self.next, kind)
            })
            .clone()
    }

    fn tail_name(next: &mut [usize; 3], kind: usize) -> String {
        let initial = ["'e", "'d", "'r"][kind];
        let n = &mut next[kind];
        *n += 1;
        if *n == 1 {
            initial.into()
        } else {
            format!("{initial}{}", *n - 1)
        }
    }

    fn granted<'a>(
        &mut self,
        i: Id,
        grant: &Grant,
        sites: impl Iterator<Item = &'a Exchange<Ty>> + Clone,
    ) -> String {
        let name = self.tail(i);
        if grant.names.is_empty() {
            name
        } else {
            format!("{name}[{}]", self.families(i, grant, sites))
        }
    }

    // §7.3. Keep the full input when another stage or callback also reads it.
    fn argument(&mut self, i: Id, grant: &Grant, sites: &[Exchange<Ty>]) -> String {
        if !self.inputs.contains(&i) && self.residual.get(&i) == Some(&true) {
            return format!(
                "{}, {}",
                self.families(i, grant, sites.iter()),
                self.tail(i)
            );
        }
        self.granted(i, grant, sites.iter())
    }

    // §7.3. Compare the positions of the residuals only for display.
    // The masks, subtraction edges and activation slots stay independent.
    fn alternatives(&mut self, args: &[(Id, Grant)], sites: &[Exchange<Ty>]) -> String {
        if let [(i, grant)] = args {
            return self.argument(*i, grant, sites);
        }
        let mut ordered: Vec<_> = args.iter().collect();
        ordered.sort_by_key(|(i, grant)| (&grant.names, &self.uses[i]));
        let mut first = HashMap::new();
        for &(id, _) in &ordered {
            let same = first.entry(&self.uses[id]).or_insert(*id);
            if *same != *id && !self.inputs.contains(id) && !self.inputs.contains(same) {
                self.cooccur.insert(*id, *same);
            }
        }
        // The strict path demands the entire row. It heads the list of
        // filters just as _ does when there is no such demand.
        let mut heads = Vec::new();
        let mut parts = Vec::new();
        for (id, grant) in ordered {
            if grant.permission == Permission::Hidden {
                heads.push(self.tail(*id));
            } else {
                parts.push(self.argument(*id, grant, sites));
            }
        }
        heads.sort();
        heads.dedup();
        if let [head] = heads.as_slice() {
            if parts.is_empty() {
                return head.clone();
            }
            parts.sort();
            parts.dedup();
            return format!("{head}[{}]", parts.join("]["));
        }
        parts.extend(heads);
        parts.sort();
        parts.dedup();
        if parts.len() == 1 {
            return parts.pop().unwrap();
        }
        format!("_[{}]", parts.join("]["))
    }

    fn row_parts<'a>(
        &mut self,
        row: impl Iterator<Item = &'a Atom>,
        sites: impl Iterator<Item = &'a Exchange<Ty>> + Clone,
    ) -> families::Row<'a> {
        let mut parts = families::Row::default();
        let mut last = None;
        for atom in row {
            #[cfg(test)]
            let start = parts.variables.len();
            match atom {
                Atom::Import(i, ..) if self.pure.contains(i) => continue,
                Atom::Return(i, ..) if self.pure.contains(i) => {}
                Atom::Import(i, grant, _) => {
                    parts.variables.push(self.granted(*i, grant, sites.clone()))
                }
                Atom::Return(i, _, _, plan) => {
                    if let Some(p) = plan
                        && p.conditional(*i)
                    {
                        if p.needs_release(*i) {
                            parts.variables.push(format!("{}?", self.tail(*i)));
                        }
                    } else {
                        parts.variables.push(self.tail(*i));
                    }
                }
                Atom::Op(op, _) => {
                    // All operations of a parent carry the same merged
                    // arguments. Expand them only once, even in a nested row.
                    if last == Some((op.parent, &op.name)) {
                        continue;
                    }
                    last = Some((op.parent, &op.name));
                    parts.family(
                        &op.name,
                        sites
                            .clone()
                            .filter(|q| q.action.is_none() && q.key.0 == op.parent),
                    );
                }
            }
            #[cfg(test)]
            if let Atom::Return(i, _, _, plan) = atom {
                computation::observations::display(
                    *i,
                    plan.as_deref(),
                    self.pure.contains(i),
                    &parts.variables[start..],
                );
            }
        }
        parts
    }

    fn row(&mut self, row: &ArrowRows) -> String {
        let (items, binder) = self.row_items(row, true);
        if items.is_empty() {
            return String::new();
        }
        let row = items.join(", ");
        match binder {
            Some(name) => format!("[{row}] as {name} "),
            None => format!("[{row}] "),
        }
    }

    fn union_terms(&mut self, parts: &[Ty]) -> Vec<String> {
        parts
            .iter()
            .map(|part| {
                let text = self.ty(part);
                if matches!(part, Ty::Arrow(..)) {
                    format!("({text})")
                } else {
                    text
                }
            })
            .collect()
    }

    fn associated(&mut self, demand: &Element) -> String {
        let upper = match &demand.upper {
            Some(ItemBound::Scalar(b)) => Some(*b),
            Some(ItemBound::Views(views)) => {
                if let [only] = views.as_slice() {
                    return self.ty(only);
                }
                let parts = views.iter().map(|view| self.ty(view)).collect::<Vec<_>>();
                return format!("({})", parts.join(" & "));
            }
            _ => None,
        };
        self.ty(&Ty::Input(demand.item, upper))
    }

    fn ty(&mut self, t: &Ty) -> String {
        self.ty_with_record_view(t, None)
    }

    fn ty_with_record_view(&mut self, t: &Ty, view: Option<&defaults::RecordResultView>) -> String {
        match t {
            Ty::Packed(t) => t.text(),
            Ty::Enum(head, _) if head.owner == Nominal::Symbols => {
                let Some(fields) = symbol_fields(t) else {
                    return "…".into();
                };
                if fields.is_empty() {
                    return ":{}".into();
                }
                let mut tags = Vec::with_capacity(fields.len());
                for (field, slot) in fields {
                    let (Field::Name(name), Ty::Arrow(payload, _, _)) = (field, slot) else {
                        return "…".into();
                    };
                    let value = self.ty(payload);
                    // §4.5. Each ungrouped type argument starts a new
                    // payload in the tag grammar. Keep applications whole.
                    let group = matches!(
                        payload.as_ref(),
                        Ty::Arrow(..)
                            | Ty::List(..)
                            | Ty::Enum(..)
                            | Ty::Packed(..)
                            | Ty::Union(..)
                    ) || matches!(payload.as_ref(), Ty::Output(vars, b)
                        if vars.is_empty() && b.scalars.has_alternatives() && !b.unit && !b.range);
                    tags.push(if value == "()" {
                        format!(":{name}")
                    } else if group {
                        format!(":{name} ({value})")
                    } else {
                        format!(":{name} {value}")
                    });
                }
                tags.join(" | ")
            }
            Ty::Enum(head, item) if head.owner == Nominal::Reference => {
                let Ty::Arrow(input, row, output) = item.as_ref() else {
                    unreachable!("reference shape")
                };
                let effects = self.row_items(row, false).0;
                let latent = match effects.as_slice() {
                    [v] if v.starts_with('\'') => v.clone(),
                    _ => format!("'[{}]", effects.join(", ")),
                };
                let center = if matches!(output.as_ref(), Ty::Input(..)) {
                    input
                } else {
                    output
                };
                // A returned cell carries its initialized contents. Its
                // private write port is not a caller-supplied argument.
                let value = match (input.as_ref(), output.as_ref()) {
                    (Ty::Input(id, _), Ty::Output(vars, b))
                        if vars.contains(id) && (*b != Bound::NEVER || vars.len() > 1) =>
                    {
                        self.ty(&Ty::Output(
                            vars.iter().copied().filter(|v| v != id).collect(),
                            *b,
                        ))
                    }
                    _ => self.ty(center),
                };
                if matches!(
                    center.as_ref(),
                    Ty::Arrow(..) | Ty::Enum(..) | Ty::Packed(..) | Ty::List(..)
                ) || matches!(center.as_ref(), Ty::Output(_, b) if b.scalars.has_alternatives() && !value.starts_with('('))
                {
                    format!("ref {latent} ({value})")
                } else {
                    format!("ref {latent} {value}")
                }
            }
            Ty::Enum(head, args) if matches!(head.owner, Nominal::MultiEnum(_)) => {
                let Ty::Product(items, layout) = args.as_ref() else {
                    return head.name.to_string();
                };
                if let Some(params) = &layout.enum_parameters {
                    return self.applied_enum(&head.name, items, params);
                }
                let mut text = head.name.to_string();
                for arg in items.values() {
                    let part = self.ty(arg);
                    text.push(' ');
                    if matches!(arg, Ty::Arrow(..) | Ty::Packed(..) | Ty::List(..))
                        || matches!(arg,Ty::Enum(h,_) if !matches!(h.owner,Nominal::Error{unary:false,..}|Nominal::Struct{unary:false,..}))
                    {
                        text.push_str(&format!("({part})"));
                    } else {
                        text.push_str(&part);
                    }
                }
                text
            }
            Ty::Enum(head, _) if head.owner == Nominal::Opaque(text::CHAR) => "char".into(),
            Ty::Enum(head, args) if head.layout.is_some() => {
                let Ty::Product(items, _) = args.as_ref() else {
                    return head.name.to_string();
                };
                if let Some(layout) = &head.layout
                    && layout.arity > 0
                    && layout.nested()
                {
                    let mut params = Vec::new();
                    for (slot, arg) in items.values().enumerate() {
                        if layout.stores_input(slot)
                            && let Ty::Arrow(consume, _, supply) = arg
                        {
                            let value = match (consume.as_ref(), supply.as_ref()) {
                                (Ty::Input(i, Some(upper)), Ty::Output(vars, Bound::NEVER))
                                    if vars.as_slice() == [*i] =>
                                {
                                    upper.to_string()
                                }
                                (_, Ty::Input(..)) => self.ty(consume),
                                _ => self.ty(supply),
                            };
                            params.push(value);
                        } else if layout.invariant_parameter(slot)
                            && let Ty::List(_, item, _, _) = arg
                        {
                            params.push(self.ty(item));
                        } else if layout.rows.get(slot) == Some(&true)
                            && let Ty::Arrow(_, row, _) = arg
                        {
                            let items = self.row_items(row, false).0;
                            params.push(match items.as_slice() {
                                [v] if v.starts_with('\'') => v.clone(),
                                _ => format!("'[{}]", items.join(", ")),
                            });
                        } else {
                            params.push(self.ty(arg));
                        }
                    }
                    return if params.len() == 1 {
                        format!("{} {}", head.name, params[0])
                    } else {
                        format!("{}({})", head.name, params.join(", "))
                    };
                }
                if items.len() > 1 {
                    let params = items.values().map(|arg| self.ty(arg)).collect::<Vec<_>>();
                    return format!("{}({})", head.name, params.join(", "));
                }
                let mut text = head.name.to_string();
                for arg in items.values() {
                    let part = self.ty(arg);
                    text.push(' ');
                    if matches!(
                        arg,
                        Ty::Arrow(..) | Ty::Enum(..) | Ty::Packed(..) | Ty::List(..)
                    ) {
                        text.push_str(&format!("({part})"));
                    } else {
                        text.push_str(&part);
                    }
                }
                text
            }
            Ty::Enum(head, _)
                if matches!(
                    head.owner,
                    Nominal::Struct { unary: false, .. }
                        | Nominal::Error { unary: false, .. }
                        | Nominal::Opaque(_)
                ) || head.layout.as_ref().is_some_and(|layout| layout.arity == 0) =>
            {
                head.name.to_string()
            }
            Ty::List(center, item, None, ListHead::Known(Container::Literal, _))
                if self.binding =>
            {
                // The constructor and its argument are separate unknowns (§4b.1).
                let fresh = self.fresh(true);
                let head = self.heads.entry(*center).or_insert(fresh).clone();
                if let Ty::Union(parts) = item.as_ref() {
                    let mut terms = self.union_terms(parts);
                    terms.push(self.value_name(*center, true));
                    return format!("(array | {head}){}", union(terms));
                }
                let mut element = self.ty(item);
                if matches!(item.as_ref(),Ty::Output(vars,lower) if vars.is_empty() && *lower!=Bound::NEVER)
                {
                    element = format!("{element} | {}", self.value_name(*center, true));
                }
                format!("(array | {head})({element})")
            }
            Ty::List(_, item, _, _) | Ty::Enum(_, item) => {
                let name = match t {
                    Ty::Enum(head, _) => &*head.name,
                    Ty::List(_, _, _, ListHead::Known(kind, _)) => kind.name(),
                    Ty::List(_, _, _, ListHead::Indexed { .. }) => Container::List.name(),
                    _ => unreachable!(),
                };
                let text = self.ty(item);
                if matches!(
                    item.as_ref(),
                    Ty::Arrow(..) | Ty::Packed(..) | Ty::List(..) | Ty::Enum(..)
                ) || matches!(item.as_ref(), Ty::Output(vars, Bound { scalars: u, unit: false, range: false })
                        if vars.is_empty() && u.has_alternatives())
                {
                    format!("{name} ({text})")
                } else {
                    format!("{name} {text}")
                }
            }
            Ty::Union(parts) => union(self.union_terms(parts)),
            Ty::Product(fields, layout) => {
                let tuple = product::tuple(fields);
                // Use this view only at its own product. Do not invent types
                // for missing columns, or interpret a tuple as a record.
                let view = view.filter(|view| {
                    let written = &view.declared.written;
                    tuple == product::tuple(written)
                        && (!tuple || written.len() == fields.len())
                        && written.keys().all(|key| fields.contains_key(key))
                });
                let mut items: Vec<_> = fields
                    .iter()
                    .filter(|(key, _)| view.is_none_or(|v| v.declared.written.contains_key(*key)))
                    .map(|(key, v)| {
                        let child = view.and_then(|v| v.children.get(key)).map(Arc::as_ref);
                        let value = self.ty_with_record_view(v, child);
                        match key {
                            Field::Name(name) => {
                                let optional = view.map_or_else(
                                    || layout.optional.contains(key),
                                    |v| !v.declared.requires(key),
                                );
                                let mark = if optional { "?" } else { "" };
                                format!("{name}{mark}: {value}")
                            }
                            Field::Index(_) => value,
                        }
                    })
                    .collect();
                if layout.open && view.is_none() {
                    items.push("..".into());
                }
                let text = items.join(", ");
                if tuple {
                    let comma = if fields.len() == 1 { "," } else { "" };
                    format!("({text}{comma})")
                } else {
                    format!("{{{text}}}")
                }
            }
            Ty::Top => "any".into(),
            Ty::Input(i, upper) => match (self.live.contains(i), upper) {
                (true, None) => self.value(*i),
                (true, Some(b)) => format!("({} & {})", self.value(*i), b),
                (false, None) => "any".into(),
                (false, Some(b)) => b.to_string(),
            },
            Ty::Output(vars, b) => {
                // The concrete origins kept for reopening a spread may
                // contain other copies of the projected callback input.
                // Only negative leaves of the public tree bind names.
                let mut parts = Vec::with_capacity(vars.len());
                for &i in vars {
                    if self.derived.contains(&i) {
                        continue;
                    }
                    if self
                        .parameters
                        .as_ref()
                        .is_none_or(|public| public.contains(&i))
                    {
                        let name = self.value(i);
                        if self.aliases.is_empty() || !parts.contains(&name) {
                            parts.push(name);
                        }
                    }
                }
                if *b != Bound::default() || parts.is_empty() {
                    parts.push(b.to_string());
                }
                if parts.len() == 1 {
                    parts.pop().unwrap()
                } else {
                    format!("({})", parts.join(" | "))
                }
            }
            Ty::Arrow(a, r, b) => {
                let arg = self.ty(a);
                let arg = if matches!(a.as_ref(), Ty::Arrow(..))
                    || symbol_fields(a).is_some_and(|tags| tags.len() > 1)
                {
                    format!("({arg})")
                } else {
                    arg
                };
                let arg = match (&*r.arguments, r.result.as_slice()) {
                    (args, _) if !args.is_empty() => {
                        format!("{arg} [{}]", self.alternatives(args, &r.families))
                    }
                    (_, [Atom::Import(_, _, inputs)]) if !inputs.is_empty() => {
                        let mut names: Vec<_> = inputs.iter().map(|&i| self.tail(i)).collect();
                        names.sort();
                        format!("{arg} [{}]", names.join(", "))
                    }
                    _ => arg,
                };
                let row = self.row(r);
                let result = self.ty_with_record_view(b, r.output_record_presence.as_deref());
                format!("{arg} -> {row}{result}")
            }
        }
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.range {
            let other = Self {
                range: false,
                ..*self
            };
            return if other == Self::default() {
                f.write_str("range")
            } else {
                write!(f, "({other} | range)")
            };
        }
        match (self.scalars, self.unit) {
            (Union::NEVER, true) => f.write_str("()"),
            (u, true) => write!(f, "({u} | ())"),
            (u, false) => u.fmt(f),
        }
    }
}
