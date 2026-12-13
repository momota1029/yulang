//! Structured payloads travel as a single immutable packet. Each
//! producer is checked before packing. Reuse the variant dispatch
//! instructions to unpack only the source selected at runtime.
use super::*;

impl Catalog {
    pub(in super::super) fn is_link(&self, id: usize) -> bool {
        matches!(self.errors.variants[&id].payload, Payload::From(..))
    }
}

impl Driver<'_> {
    pub(in super::super) fn absent_packet(&mut self, id: usize, site: &Node) -> Check<Data> {
        let fresh = |d: &mut Self, node: &Node| -> Check<Data> {
            let t = Payload::plain(node, &d.types)?;
            Ok(d.fresh_port(t).data(Some(t)))
        };
        match &self.effects.catalog.errors.variants[&id].payload {
            Payload::Tuple(fields) => {
                let fields = fields.clone();
                Ok(Data::Tuple(
                    fields
                        .iter()
                        .map(|t| fresh(self, t))
                        .collect::<Check<Vec<_>>>()?
                        .into(),
                ))
            }
            Payload::Record(fields) => {
                let fields = fields.clone();
                let values = fields
                    .into_iter()
                    .map(|(k, t)| Ok((k, fresh(self, &t)?)))
                    .collect::<Check<Fields>>()?;
                Ok(Data::Record(None, Rc::new(values)))
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(in super::super) fn packet(&mut self, id: usize, arg: Data, site: &Node) -> Check<Port> {
        let value = self.error_payload(id, arg, site)?;
        if matches!(
            self.effects.catalog.errors.variants[&id].payload,
            Payload::From(..)
        ) {
            return self.port(value, site);
        }
        self.port(Tag::Error(id).build(value), site)
    }

    pub(in super::super) fn packet_input(
        &mut self,
        packets: &[Option<usize>],
        site: &Node,
    ) -> Check<Port> {
        let inputs = packets
            .iter()
            .map(|s| s.map(Port::Variant).ok_or_else(|| unsupported(site)))
            .collect::<Check<Vec<_>>>()?;
        self.join_closures(&inputs, site)
    }

    pub(in super::super) fn open_packet(
        &mut self,
        id: usize,
        packet: Data,
        site: &Node,
    ) -> Check<Data> {
        let names = match &self.effects.catalog.errors.variants[&id].payload {
            Payload::From(..) => return Ok(packet),
            Payload::Record(fields) => Some(fields.iter().map(|p| p.0.clone()).collect::<Vec<_>>()),
            _ => None,
        };
        let Data::Variant(slot, origin) = packet else {
            return Err(mismatch(site));
        };
        let value = self.dispatch_variant(slot, origin, site, |_, v| {
            let Data::Symbol(Tag::Error(op), Some(arg)) = v else {
                return Err(mismatch(site));
            };
            if op != id {
                return Err(mismatch(site));
            }
            match arg.as_ref() {
                Data::Record(_, fields) => Ok(Data::Tuple(
                    names
                        .as_ref()
                        .ok_or_else(|| mismatch(site))?
                        .iter()
                        .map(|k| fields[k].clone())
                        .collect(),
                )),
                _ => Ok(arg.as_ref().clone()),
            }
        })?;
        if let Some(names) = names {
            let Data::Tuple(values) = value else {
                return Err(mismatch(site));
            };
            return Ok(Data::Record(
                None,
                Rc::new(names.into_iter().zip(values.iter().cloned()).collect()),
            ));
        }
        Ok(value)
    }

    pub(super) fn error_payload(&mut self, id: usize, arg: Data, site: &Node) -> Check<Data> {
        match &self.effects.catalog.errors.variants[&id].payload {
            Payload::Tuple(types) => {
                let Data::Tuple(xs) = arg else {
                    return Err(mismatch(site));
                };
                if types.len() != xs.len() {
                    return Err(error(site, Cause::Arity));
                }
                let types = types.clone();
                let items = xs
                    .iter()
                    .zip(&types)
                    .map(|(x, t)| self.expect(x.clone(), t, site))
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(items.into()))
            }
            Payload::Record(types) => {
                let Data::Record(_, fields) = arg else {
                    return Err(mismatch(site));
                };
                if types.len() != fields.len() {
                    return Err(mismatch(site));
                }
                let mut out = Fields::new();
                for (name, t) in types.clone() {
                    let value = fields.get(&name).ok_or_else(|| mismatch(site))?;
                    out.insert(name, self.expect(value.clone(), &t, site)?);
                }
                Ok(Data::Record(None, Rc::new(out)))
            }
            Payload::From(name, _) => {
                if !self.all_tags(&arg, |tag|matches!(tag,Tag::Error(op) if self.effects.catalog.errors.variants[op].owner==*name)){
                    return Err(mismatch(site));
                }
                Ok(arg)
            }
            _ => {
                let input = self.effects.catalog.ops[id].input;
                Ok(self.typed_port(arg, input, site)?.data(Some(input)))
            }
        }
    }

    pub(in super::super::super) fn all_tags(
        &self,
        value: &Data,
        test: impl Fn(&Tag) -> bool,
    ) -> bool {
        let check = |v: &Data| matches!(v,Data::Symbol(tag,_) if test(tag));
        match value {
            Data::Variant(i, _) => self
                .effects
                .closures
                .get(&self.effects.origin(*i))
                .is_some_and(|cases| !cases.is_empty() && cases.iter().all(|v| check(&v.body))),
            _ => check(value),
        }
    }
}
