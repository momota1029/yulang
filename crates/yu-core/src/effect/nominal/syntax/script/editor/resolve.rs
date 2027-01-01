use super::*;

impl Analysis {
    pub(in super::super) fn resolve(
        &mut self,
        scope: &Link,
        statements: &[Node],
        library: Option<(&Prelude, &syntax::modules::Imports)>,
    ) {
        let file = |n: &Node| {
            if scope.flat {
                Some(0)
            } else {
                scope.source_of(n).map(|_| scope.source_id(n))
            }
        };
        for (i, item) in statements.iter().enumerate() {
            let Some(id) = file(item) else {
                if library.is_some()
                    && let Some(program) = scope.at(i).program()
                {
                    self.standard.declare(scope.at(i).key(), program, item);
                }
                continue;
            };
            let range = match item.kind() {
                K::BindingStatement => match item.first_child() {
                    Some(head) => span(head.text_range()),
                    None => continue,
                },
                K::IdentifierExpression | K::StringLiteral => span(item.text_range()),
                _ => continue,
            };
            let tokens = &self.files[id].tokens;
            let start = tokens.partition_point(|t| t.range.start < range.start);
            for t in tokens[start..]
                .iter()
                .take_while(|t| t.range.start < range.end)
            {
                if let Some(s) = t.symbol
                    && t.declaration
                    && !self.symbols[s].local
                {
                    self.globals
                        .insert(scope.at(i).binding_key(&self.symbols[s].name), s);
                }
            }
        }
        for (i, item) in statements.iter().enumerate() {
            let Some(id) = file(item) else { continue };
            let at = scope.at(i);
            let file = &mut self.files[id];
            for head in item
                .descendants()
                .filter(|n| n.kind() == K::IdentifierExpression)
            {
                let tails: Vec<_> =
                    std::iter::successors(head.next_sibling(), |n| n.next_sibling())
                        .take_while(|n| n.kind() == K::PathTail)
                        .collect();
                let leaf = tails.last().unwrap_or(&head);
                let Some(name) = tokens(leaf).find(|t| t.kind() == K::Identifier) else {
                    continue;
                };
                let start = usize::from(name.text_range().start());
                let Ok(t) = file.tokens.binary_search_by_key(&start, |t| t.range.start) else {
                    continue;
                };
                let token = &mut file.tokens[t];
                if token.declaration
                    || token.kind == "property"
                    || token.symbol.is_some_and(|s| self.symbols[s].local)
                {
                    continue;
                }
                let key = if tails.is_empty() {
                    let Ok(found) = at.lookup(name.text(), &head) else {
                        continue;
                    };
                    found.map(str::to_owned)
                } else {
                    at.path(&head, &tails).ok()
                };
                if let Some(&s) = key.as_ref().and_then(|key| self.globals.get(key)) {
                    token.symbol = Some(s);
                    token.kind = self.symbols[s].kind;
                } else if token.symbol.is_none()
                    && let Some((lib, imports)) = library
                    && file.text.get(token.range.clone()) == Some(name.text())
                {
                    let key = key.or_else(|| {
                        if tails.is_empty() {
                            standard::unqualified(lib, imports, name.text(), &head)
                        } else {
                            standard::qualified(at, &head, &tails)
                        }
                    });
                    if let Some(key) = key {
                        self.standard.record(lib, id, start, key);
                    }
                }
            }
        }
    }

    pub(in super::super) fn inferred(&mut self, driver: &Driver<'_>) {
        self.standard.inferred(driver);
        for (key, &i) in &self.globals {
            let Some(value) = driver.linked_value(key) else {
                continue;
            };
            let Some(s) = driver
                .stored
                .original(key, value)
                .and_then(|s| driver.stored.public(s.clone()))
            else {
                continue;
            };
            self.symbols[i].ty = Some(s.to_string());
            let Some(def) = value.row_definition() else {
                continue;
            };
            let file = &self.files[self.symbols[i].file];
            for (param, domain) in def.params.iter().zip(s.domains()) {
                let super::super::bindings::Param::Pattern { node, .. } = param else {
                    continue;
                };
                let Some(head) = node
                    .first_child()
                    .filter(|n| n.kind() == K::IdentifierPattern)
                else {
                    continue;
                };
                let Some(name) = tokens(&head).find(|t| t.kind() == K::Identifier) else {
                    continue;
                };
                let offset = usize::from(name.text_range().start());
                if let Some(token) = file.token_at(offset)
                    && token.declaration
                    && let Some(id) = token.symbol
                    && self.symbols[id].kind == "parameter"
                {
                    self.symbols[id].ty.get_or_insert(domain);
                }
            }
        }
    }
}
