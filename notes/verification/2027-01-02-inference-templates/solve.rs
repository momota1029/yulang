// A projection in local port order. No syntax nodes, source offsets or pointers.
impl Graph {
    pub(super) fn template_snapshot(&self, phase: &str) {
        use super::template_mask;
        use std::fmt::Write;

        // Each tagged record contains one typed tuple. Debug quotes the labels
        // and escapes embedded quotes. Escape whitespace and '%' for the log.
        fn token(s: String) -> String {
            let mut out = String::with_capacity(s.len());
            for b in s.bytes() {
                if b.is_ascii_graphic() && b != b'%' {
                    out.push(char::from(b));
                } else {
                    write!(out, "%{b:02x}").unwrap();
                }
            }
            out
        }
        fn bits<const N: usize>(flags: [bool; N]) -> usize {
            flags.into_iter().fold(0, |n, b| 2 * n + usize::from(b))
        }
        let mut shape = String::new();
        let mut facts = String::new();
        macro_rules! record {
            ($tag:literal, $($x:expr),+ $(,)?) => {
                write!(shape, concat!("|", $tag, "{:?}"), ($($x,)+)).unwrap()
            };
        }

        let n = self.ports.len();
        record!(
            "roots",
            n,
            self.logical_id(n),
            &self.members,
            &self.projections,
            self.initializer,
            &self.boundaries,
            &self.environment
        );
        write!(facts, "{n}").unwrap();
        let cap = |b: Option<Bound>| b.map_or(0, |x| 1 + template_mask(x));
        for (i, p) in self.ports.iter().enumerate() {
            if !self.before[i].is_empty() {
                record!("before", i, &self.before[i]);
            }
            if let Some(item) = self.list_center(i) {
                record!(
                    "list",
                    i,
                    item,
                    self.list_sites.get(&i),
                    self.containers.get(&i),
                    self.indexed_inputs.get(&i),
                    self.sequence_consumers.contains(&i)
                );
            }
            if let Some((head, child)) = self.variants.get(&i) {
                record!(
                    "variant",
                    i,
                    head.owner,
                    &head.name,
                    head.layout.is_some(),
                    child,
                    self.enum_sites.get(&i),
                    self.declared_variants.contains(&i)
                );
            }
            if let Some(fields) = self.products.get(&i) {
                record!(
                    "product",
                    i,
                    &**fields,
                    self.provided.contains(&i),
                    self.optional.get(&i),
                    self.open_records.contains(&i)
                );
            }
            if let Some(keys) = self.required.get(&i) {
                let mut keys: Vec<_> = keys.iter().collect();
                keys.sort_unstable();
                record!("required", i, keys);
            }
            if let Some(bounds) = self.product_bounds.get(&i) {
                record!("bounds", i, bounds);
            }
            if let Some(row) = self.declared_record_presence.get(&i) {
                record!("declared", i, &row.written);
            }
            if let Some(row) = self.result_record_views.get(&i) {
                record!("view", i, &row.declared.written);
            }
            if self.automatic.contains(&i) {
                record!("automatic", i);
            }
            if self.field_writes.contains(&i) {
                record!("write", i);
            }
            if let Some(row) = self.computations.get(&i) {
                record!("computation", i, row);
            }
            let flags = bits([
                p.needs_arrow(),
                p.block_document(),
                p.annotated(),
                p.top(),
                p.dividing(),
                p.list_pin(),
                p.explicit_item_reads_only(),
                p.literal_center(),
                p.branch_join(),
                p.joined_items(),
                p.top_skeleton(),
                p.has_product(),
                p.has_variant(),
                p.sequence.required(),
                self.weak_operators.contains(&i),
            ]);
            let alt = self.assumed.alternatives.get(i).copied().flatten();
            write!(
                facts,
                "|{},{},{},{},{},{},{},{}",
                template_mask(p.lower),
                cap(p.upper),
                cap(alt),
                cap(p.written_scalar_result),
                p.closed_number.map_or(0, |x| x as usize + 1),
                p.result as usize,
                p.item_origin as usize,
                flags
            )
            .unwrap();
        }
        for (i, a) in self.arrows.iter() {
            record!("arrow", i, a.input, a.output, a.latent);
        }
        for (at, a) in self.direct.stages.iter() {
            record!("direct", at, a.input, a.output, a.latent);
        }
        for (i, values) in self.rows.iter().enumerate() {
            record!(
                "row",
                values,
                self.rows.forwarding(i),
                self.repeated.contains(&i),
                self.choices.contains(&i),
                self.last.get(&i),
                self.handled.get(&i)
            );
        }
        record!(
            "effects",
            &self.operations,
            &self.pure_rows,
            &self.local_rows
        );
        record!(
            "edges",
            &self.pending,
            &self.pending_reads,
            &self.tuple_reads
        );
        for p in &self.positions {
            record!("position", p.input, p.index, p.result);
        }
        for (i, spread) in &self.spreads {
            record!("spread", i, spread.tail, &spread.fixed);
        }
        record!("defaults", &self.defaults, &self.default_thunks);
        for c in &self.pending_calls {
            let args: Vec<_> = c.args.iter().map(|(i, row, _)| (*i, *row)).collect();
            record!(
                "call",
                c.input,
                c.callee,
                args,
                c.now,
                c.result,
                c.block_draws.len()
            );
        }
        let plans: Vec<_> = self.plans.iter().map(|(_, insert)| *insert).collect();
        record!("plans", plans);
        record!("operators", &self.operators, &self.dense_ops);
        for (a, b, kind) in &self.comparisons {
            match kind {
                Comparison::Equality => record!("eq", a, b),
                Comparison::Order { methods, .. } => record!("order", a, b, methods),
            }
        }
        for (owner, key, item) in &self.elements {
            let selector = key.as_ref().map(|k| {
                (
                    k.collection,
                    k.explicit,
                    k.port,
                    &k.consumed,
                    &k.rows,
                    k.member.is_some(),
                    k.declaration.is_some(),
                )
            });
            record!("element", owner, selector, item);
        }
        for (center, index, rhs, old, _) in &self.indexed_writes {
            record!("indexed", center, index, rhs, old);
        }
        let shape = token(shape);
        eprintln!(
            "STATE {phase} {shape} {facts} {} {}",
            self.probing as u8, self.decision_only as u8
        );
    }
}
