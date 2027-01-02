// Inserted before Source::expr starts construction. No recursive lookup.
impl Source<'_, '_> {
    fn template_front(&self, n: &Node) {
        let flags = [
            self.d.retain_operands(),
            self.d.selections.is_some(),
            self.g.has_casts(),
            self.g.source_closures_enabled(),
            self.g.immediate_locals(),
            self.d.link.is_some(),
            self.d.may_use_any,
        ]
        .into_iter()
        .fold(0usize, |bits, f| bits * 2 + f as usize);
        let mut tokens = vec![];
        let mut add = |node: &Node| {
            let tag = match node.kind() {
                K::IdentifierExpression => {
                    let green = node.green();
                    if let Some(name) = bindings::single_name(&green)
                        && !matches!(name, "true" | "false")
                        && let Some(&i) = self.params.get(name)
                    {
                        self.g.trace_slot(i)
                    } else {
                        format!("name={}", node.text().to_string().escape_default())
                    }
                }
                K::InfixOperatorUse | K::PrefixOperatorUse => {
                    format!("op={}", node.text().to_string().escape_default())
                }
                k => format!("{k:?}"),
            };
            tokens.push(tag.replace(' ', "\\x20"));
        };
        if n.kind() == K::IdentifierExpression {
            add(n);
        } else {
            for c in n.children() {
                add(&c);
            }
        }
        eprintln!("FRONT {flags} {}", tokens.join(" "));
    }
}
