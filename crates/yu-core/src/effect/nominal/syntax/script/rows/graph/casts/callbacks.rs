//! §6.5 and CallbackArguments.supplied. A higher-order argument can
//! require a conversion even when the callee has a polymorphic domain.
//! Keep the plan at this use of the callback. A plain forwarding
//! parameter without an arrow has no such boundary.
use super::*;

impl Graph {
    pub(super) fn call_boundary(&mut self, value: Id, target: Id, site: Option<&Node>) -> Id {
        if self.has_casts()
            && let Some(site) = site
            && let Some(given) = self.ports[value].arrow
            && let Some(wanted) = self.ports[target].arrow
            && !self.field_reads.contains_key(&self.written(given.input))
            && let Some(input) = self.callback_domain(given.input, DEPTH)
        {
            // The caller supplies values to the callback. The reverse
            // edge on function domains must see the converted value,
            // never both that value and the original argument.
            let checked = self.enter(wanted.input, given.input);
            if checked != wanted.input {
                self.flow(checked, given.input);
                self.callback_inputs.push((site.clone(), Rc::new(input)));
                let result = self.expected(given.output, wanted.output);
                return self.arrow(wanted.input, result, given.latent);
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
