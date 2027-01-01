//! ImmediateRows.immediate. A value read that cannot open a row uses
//! the ordinary expression sites but needs no private argument sink.
use super::*;

pub(super) enum Singleton<'a> {
    Number(Base),
    Local(&'a str, Id),
}

impl Source<'_, '_> {
    // One exact green child per step, including trivia. The operand,
    // chain and optional ML argument therefore have identical ranges.
    // Check eligibility before recording a read or allocating a port.
    pub(super) fn singleton_read<'n>(&self, root: &'n Node) -> Option<Singleton<'n>> {
        #[cfg(test)]
        if tests::EAGER.get() {
            return None;
        }
        fn only(n: &rowan::GreenNodeData) -> Option<&rowan::GreenNodeData> {
            let mut children = n.children();
            if children.len() != 1 {
                return None;
            }
            children.next()?.into_node()
        }
        let std::borrow::Cow::Borrowed(green) = root.green() else {
            return None;
        };
        let chain = if root.kind() == K::MlArgument {
            only(green)?
        } else {
            green
        };
        if chain.kind() != K::OperatorChain.into() {
            return None;
        }
        let head = only(chain)?;
        if head.text_len() == 0.into()
            || self.marker.is_some()
            || self.d.selections.is_some()
            || self.g.source_closures_enabled()
            || self.g.has_casts()
        {
            return None;
        }
        if head.kind() == K::IntegerLiteral.into() {
            return Some(Singleton::Number(Base::Int));
        }
        if head.kind() == K::FloatLiteral.into() {
            return Some(Singleton::Number(Base::Float));
        }
        if head.kind() != K::IdentifierExpression.into() || !self.g.immediate_locals() {
            return None;
        }
        let name = bindings::single_name(head)?;
        if matches!(name, "true" | "false") {
            return None;
        }
        Some(Singleton::Local(name, *self.params.get(name)?))
    }

    pub(super) fn load_singleton(
        &mut self,
        root: &Node,
        read: Singleton<'_>,
        now: Id,
    ) -> Option<Id> {
        #[cfg(test)]
        let before = self.argument_state(now);
        let value = match read {
            Singleton::Number(base) => self.g.number(base),
            Singleton::Local(name, port) => {
                // No cast trace, stored function, or computation. Keep
                // captured names, field uses and fresh empty-list reads.
                self.g.mention(name, port);
                self.read_port(port, now)?
            }
        };
        self.g.singleton_head(value, root);
        #[cfg(test)]
        {
            let first = root.first_child().unwrap();
            let head = if root.kind() == K::MlArgument {
                first.first_child().unwrap()
            } else {
                first
            };
            events::literal(self.g, &head);
            assert_eq!(self.argument_state(now), before);
            if root.kind() == K::MlArgument {
                self.g.immediate_argument();
                tests::OMITTED.update(|n| n + 1);
            }
        }
        Some(value)
    }

    pub(super) fn actual_computation(&mut self, node: &Node, now: Id) -> Option<(Id, Option<Id>)> {
        #[cfg(test)]
        if tests::EAGER.get() {
            return self.computation(|source, row| source.actual(node, row));
        }
        if node.kind() == K::OperatorChain {
            // An application plan belongs to the complete chain. Keep its
            // collection and editor selections on the ordinary path.
            if !self.d.retain_operands()
                && self.d.selections.is_none()
                && node.green().children().len() == 1
                && let Some(head) = node.first_child()
            {
                if let Some(read) = self.immediate(&head) {
                    return self.without_sink(&head, read, Some(node), now);
                }
                // The head is the entire chain. Reuse its cursor when a
                // row is needed too. Braces can be an argument record and
                // a with-body installs its environment before chain_parts.
                if !matches!(
                    head.kind(),
                    K::BracedStatementBlockExpression | K::WithBodyTail
                ) {
                    return self.computation(|s, row| {
                        s.expr_with(node, |s| {
                            s.chain_parts(node, std::slice::from_ref(&head), row, false)
                        })
                    });
                }
            }
        } else if let Some(read) = self.immediate(node) {
            return self.without_sink(node, read, None, now);
        }
        self.computation(|source, row| source.actual(node, row))
    }

    // Equality also recognizes derived error constructors before the
    // ordinary operand rules. Keep that precedence even on a bare name.
    pub(super) fn ordered_operand(
        &mut self,
        argument: Group<'_>,
        op: Option<Infix>,
        now: Id,
    ) -> Option<Id> {
        if op == Some(Infix::Eq) {
            return self.ordered(now, |s, row| s.comparison_operand(argument, Infix::Eq, row));
        }
        let (value, row) = self.operand_computation(argument, now)?;
        if let Some(r) = row {
            self.g
                .stage(now, r, self.d.junction.as_ref().map(|f| f.offers));
        }
        Some(value)
    }

    pub(super) fn operand_computation(
        &mut self,
        argument: Group<'_>,
        now: Id,
    ) -> Option<(Id, Option<Id>)> {
        if let Group::Operand([head]) = &argument
            && self.d.selections.is_none()
            && let Some(read) = self.immediate(head)
        {
            return self.without_sink(head, read, None, now);
        }
        self.computation(|source, row| source.group(argument, row))
    }

    fn immediate<'n>(&self, head: &'n Node) -> Option<Read<'n>> {
        #[cfg(test)]
        if tests::EAGER.get() {
            return None;
        }
        match head.kind() {
            K::IntegerLiteral | K::FloatLiteral => Some(Read::Literal),
            K::StringLiteral | K::ParenthesizedExpression | K::ListExpression
                if head.green().children().all(|c| c.into_node().is_none()) =>
            {
                Some(Read::Literal)
            }
            K::IdentifierExpression => {
                let name = plain_identifier(head)?;
                if matches!(name, "true" | "false") {
                    return Some(Read::Literal);
                }
                if !self.g.immediate_locals() || self.marker.is_some() {
                    return None;
                }
                // A lexical binding shadows a possible bare return.
                Some(Read::Local(name, *self.params.get(name)?))
            }
            _ => None,
        }
    }

    fn without_sink(
        &mut self,
        head: &Node,
        read: Read<'_>,
        chain: Option<&Node>,
        now: Id,
    ) -> Option<(Id, Option<Id>)> {
        #[cfg(test)]
        let before = self.argument_state(now);
        // Neither branch can use the ambient row. A local read still
        // records captures, field uses and fresh empty list occurrences.
        let load = |s: &mut Self| match read {
            Read::Literal => s.expr(head, now),
            Read::Local(name, id) => s.expr_with(head, |s| s.local_name(name, id, head, now)),
        };
        let value = match chain {
            Some(node) => self.expr_with(node, load)?,
            None => load(self)?,
        };
        #[cfg(test)]
        {
            assert_eq!(self.argument_state(now), before);
            self.g.immediate_argument();
            tests::OMITTED.update(|n| n + 1);
        }
        Some((value, None))
    }

    #[cfg(test)]
    fn argument_state(&self, now: Id) -> ([usize; 3], usize, usize, usize) {
        (
            self.g.argument_state(now),
            self.dots.len(),
            self.g.pending_calls.len(),
            self.g.pending_infix.len(),
        )
    }
}

enum Read<'a> {
    Literal,
    Local(&'a str, Id),
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static EAGER: Cell<bool> = const { Cell::new(false) };
        pub(super) static OMITTED: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn reads_and_emitting_arguments_preserve_types_and_diagnostics() {
        let lib = Prelude::standard().unwrap();
        // A substituted call also skips the argument sink. Isolate
        // ordinary applications when comparing the two row protocols.
        symbolic::set_eager(true);
        for (src, ok) in [
            ("our id x = x\nmy result = id 1\nsay result", true),
            ("our add x y = x + y\nsay: 2 + 3", true),
            ("our wrong x = 1 + true\nsay: wrong 0", false),
            ("our id x = x\nmy result = id(1)\nsay result", true),
            ("our f g x = g (g x)\nour h x = x+1\nsay (f h 2)", true),
            ("our f x = {say x; x}\nour h y = f y\nsay (h 1)", true),
            ("our f x = x+1\nour g x = f x\nsay (g true)", false),
        ] {
            OMITTED.take();
            let new = lib.check_at(src.into(), None, true);
            assert!(OMITTED.take() > 0, "{src}: {new:?}");
            EAGER.set(true);
            let old = lib.check_at(src.into(), None, true);
            EAGER.set(false);
            assert_eq!(new.is_ok(), ok, "{src}: {new:?}");
            assert_eq!(format!("{new:?}"), format!("{old:?}"), "{src}");
        }
        symbolic::set_eager(false);
    }
}
