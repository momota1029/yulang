//! A bundled handler can fix a family at a closed instance. Resolve
//! the arguments once from its annotation, after lexical parent lookup.
//! The graph and VM then consume the same specialized signatures.
use super::*;
use crate::recursive::branch::handlers::Closing;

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

pub(super) struct Tuple {
    recipe: Rc<[escape::Alternative]>,
    fields: Vec<(Base, usize)>,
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
                .get(&name)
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
        let payload = Payload::product(&group, &self.types)?;
        self.effects.catalog.ops[id].payload = payload;
        if !reply {
            return Ok(Ty::Packet(id));
        }
        let mut fields = Vec::new();
        let mut data = Vec::new();
        for t in group.children() {
            let Ty::Scalar(base) = Payload::plain(&t, &self.types)? else {
                return Err(unsupported(&t));
            };
            let field = self.fresh_port(Ty::Scalar(base));
            fields.push((base, field.slot().ok_or_else(|| mismatch(&t))?));
            data.push(field.data(None));
        }
        let recipe = Rc::from([self.recipe(Data::Tuple(data.into()), arg)?]);
        self.effects.tuples.insert(id, Tuple { recipe, fields });
        Ok(Ty::Tuple(id))
    }

    pub(super) fn tuple_reply(&mut self, id: usize) -> Port {
        let slot = self.opaque(Kind::Closure);
        self.effects
            .closures
            .insert(slot, self.effects.tuples[&id].recipe.clone());
        Port::Product(slot)
    }

    pub(super) fn tuple_answer(&mut self, id: usize, v: Data, site: &Node) -> Check<Port> {
        let Data::Tuple(items) = v else {
            return Err(mismatch(site));
        };
        let layout = &self.effects.tuples[&id];
        if items.len() != layout.fields.len() {
            return Err(mismatch(site));
        }
        let tag = layout.recipe[0].tag;
        let fields = layout.fields.clone();
        let mut sources = Vec::new();
        for (v, &(base, to)) in items.iter().zip(&fields) {
            let p = self.typed_port(v.clone(), Ty::Scalar(base), site)?;
            sources.push((to, p.slot().ok_or_else(|| mismatch(site))?));
        }
        for (to, from) in sources {
            self.steps.push(Step::Set { to, from });
        }
        let port = self.tuple_reply(id);
        self.emit_control(Control::Closing(Closing::Make {
            tag,
            to: port.slot().unwrap(),
        }));
        Ok(port)
    }
}
