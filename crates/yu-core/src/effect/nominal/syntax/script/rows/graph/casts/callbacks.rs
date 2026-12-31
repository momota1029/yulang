//! §6.5 and CallbackArguments.supplied. A higher-order argument can
//! require a conversion even when the callee has a polymorphic domain.
//! Keep the plan at this use of the callback. A plain forwarding
//! parameter without an arrow has no such boundary.
use super::*;

impl Graph {
    // When both arrows are already known, decompose their edge
    // before inspecting conversion sources. A single function
    // supplied at two reopened calls can receive two distinct tags.
    // This is the same direction as align_with_cut, including effects.
    pub(super) fn expose_callback_arguments(&mut self) {
        let mut arrows = Vec::new();
        self.pending.retain(|&(s, t)| {
            if let (Some(given), Some(wanted)) = (
                self.ports[s].arrow_in(s, &self.arrows, &self.wide_arrows),
                self.ports[t].arrow_in(t, &self.arrows, &self.wide_arrows),
            ) {
                arrows.push((given, wanted));
                return false;
            }
            true
        });
        for (given, wanted) in arrows {
            self.flow(wanted.input, given.input);
            self.flow(given.output, wanted.output);
            self.forward(given.latent, wanted.latent);
        }
    }

    pub(in super::super) fn supplied_arrow(&self, id: Id) -> Option<Arrow> {
        self.casts
            .as_ref()
            .and_then(|c| c.forwarded.get(&id).copied())
            .or_else(|| self.arrow_at(id))
    }

    pub(in super::super::super) fn forwarded_output(&mut self, id: Id, source: Id) {
        if let Some(casts) = &mut self.casts {
            casts.origins.insert(id, source);
        }
    }

    pub(in super::super) fn note_forwarded(&mut self, arrow: Arrow, value: Id, mut result: Id) {
        if !self.has_casts() || arrow.output != result {
            return;
        }
        let Some(given) = self.supplied_arrow(value) else {
            return;
        };
        let input = self.arrow_at(arrow.input);
        let casts = self.casts.as_mut().unwrap();
        // A supplied identity transmits its algorithm's argument to
        // its result. No new conversion site is introduced here.
        if let Some(wanted) = input
            && casts.origins.get(&given.output) == Some(&given.input)
        {
            casts.origins.entry(wanted.output).or_insert(wanted.input);
        }
        // Each walk follows at most one successor per port.
        // Exhausting the graph size implies a cycle.
        for _ in 0..self.ports.len() {
            let Some(next) = self.ports[result].arrow_in(result, &self.arrows, &self.wide_arrows)
            else {
                break;
            };
            result = next.output;
        }
        if self.ports[result].arrow.is_some() {
            return;
        }
        let mut current = result;
        for _ in 0..self.ports.len() {
            if current == arrow.input {
                casts.forwarded.insert(result, given);
                break;
            }
            let Some(&next) = casts.origins.get(&current) else {
                break;
            };
            current = next;
        }
    }

    pub(super) fn call_boundary(&mut self, value: Id, target: Id, site: Option<&Node>) -> Id {
        if self.has_casts()
            && let Some(site) = site
            && let Some(given) = self.supplied_arrow(value)
            && let Some(wanted) = self.arrow_at(target)
            && !self.field_reads.contains_key(&self.written(given.input))
            && let Some(input) = self.callback_domain(given.input, DEPTH)
        {
            // The caller supplies values to the callback. The reverse
            // edge on function domains must see the converted value,
            // never both that value and the original argument.
            let checked = self.enter(wanted.input, given.input);
            if checked != wanted.input {
                let actual = self.callable(value);
                self.flow(checked, actual.input);
                self.callback_inputs.push((site.clone(), Rc::new(input)));
                let result = self.expected(actual.output, wanted.output);
                return self.arrow(wanted.input, result, actual.latent);
            }
        }
        self.expected(value, target)
    }

    // Use only source expectations already present when the callback
    // is supplied. Traverse products, stopping at every list or nominal
    // head. A simple lambda need not have a named scheme at execution.
    pub(super) fn callback_domain(&self, target: Id, depth: usize) -> Option<Expected> {
        let depth = depth.checked_sub(1)?;
        if let Some(name) = self.ground_name(target, true) {
            let c = self.casts.as_ref()?;
            return c
                .rules
                .enters(c.module, name)
                .then(|| Expected::Name(name.into()));
        }
        let fields = self.products.get(&self.written(target))?;
        let mut parts = BTreeMap::new();
        for (key, &child) in fields.iter() {
            let Some(input) = self.callback_domain(child, depth) else {
                continue;
            };
            let name = match key {
                Field::Index(i) => i.to_string(),
                Field::Name(n) => n.clone(),
            };
            parts.insert(name, input);
        }
        (!parts.is_empty()).then_some(Expected::Product(parts))
    }
}
