//! A bundled handler can fix a family at a closed instance. Resolve
//! the arguments once from its annotation, after lexical parent lookup.
//! The graph and VM then consume the same specialized signatures.
use super::*;

fn arguments(eff: &Node) -> Check<Vec<Node>> {
    eff.children()
        .skip_while(|n| n.kind() == K::TypePathTail)
        .map(|n| {
            if n.kind() != K::TypeApplyArgument {
                return Err(unsupported(&n));
            }
            one(&n, K::TypeExpression)
        })
        .collect()
}

fn same_type(left: &Node, right: &Node) -> bool {
    left.kind() == right.kind()
        && tokens(left).count() == tokens(right).count()
        && tokens(left)
            .zip(tokens(right))
            .all(|(a, b)| a.kind() == b.kind() && a.text() == b.text())
        && left.children().count() == right.children().count()
        && left
            .children()
            .zip(right.children())
            .all(|(l, r)| same_type(&l, &r))
}

pub(super) fn check(eff: &Node, count: usize, instance: &[Node]) -> Check<()> {
    if count == 0 {
        return Ok(());
    }
    if count != instance.len() {
        return Err(mismatch(eff));
    }
    for (t, expected) in arguments(eff)?.iter().zip(instance) {
        if t.first_child().is_none() && identifier(t).as_deref() == Ok("_") {
            continue;
        }
        if !same_type(t, expected) {
            return Err(mismatch(t));
        }
    }
    Ok(())
}

impl Driver<'_> {
    pub(in super::super) fn specialize_parser(&mut self, handler: &Node) -> Check<()> {
        let row = handler
            .descendants()
            .find(|n| n.kind() == K::BracketRow)
            .ok_or_else(|| unsupported(handler))?;
        let eff = one(&row, K::TypeExpression)?;
        let (name, count) = Catalog::row_name(&eff)?;
        let (parent, arity) = self
            .effects
            .catalog
            .family(&name, &eff)
            .ok_or_else(|| unsupported(&eff))?;
        if count != arity || arity != 4 {
            return Err(mismatch(&eff));
        }
        let args = arguments(&eff)?;
        for id in self.effects.catalog.family_members(parent) {
            let sig = &self.effects.catalog.ops[id];
            let (input, output) = (sig.input, sig.output);
            if let Ty::Param(i) = input {
                let ty = self.fixed_argument(id, &args[i], false)?;
                self.effects.catalog.ops[id].input = ty;
            }
            if let Ty::Param(i) = output {
                let ty = self.fixed_argument(id, &args[i], true)?;
                self.effects.catalog.ops[id].output = ty;
            }
            self.effects.catalog.ops[id].family = None;
        }
        self.effects.catalog.instances.insert(parent, args);
        Ok(())
    }

    fn fixed_argument(&mut self, id: usize, arg: &Node, reply: bool) -> Check<Ty> {
        if arg.first_child().is_none() {
            let name = identifier(arg)?;
            let layout = self
                .attached
                .layouts
                .get(self.bundled.annotation(&name, arg))
                .filter(|l| l.arity == 0)
                .ok_or_else(|| unsupported(arg))?;
            if !reply {
                return Ok(Ty::Nominal(layout.id));
            }
            let Some([(_, attached::Column::Fixed(base))]) = layout.fields.as_deref() else {
                return Err(unsupported(arg));
            };
            return Ok(Ty::Record(layout.id, *base));
        }
        let group = one(arg, K::ParenthesizedTypeGroup)?;
        if reply {
            self.effects.catalog.product_output(id, &group, &self.types)
        } else {
            self.effects.catalog.ops[id].payload = Payload::product(&group, &self.types)?;
            Ok(Ty::Packet(id))
        }
    }
}
