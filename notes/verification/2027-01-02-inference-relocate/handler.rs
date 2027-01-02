//! Observe pre-validation handler instructions. Handler owners are PCs.
//! Operation IDs and lexical parameter identities stay opaque and exact.
use super::*;
use crate::recursive::branch::handlers::{Closing, HostOp, Op as Control, Source};

impl Encode<'_> {
    fn handler_input(&mut self, value: Option<usize>) {
        self.bit(value.is_some());
        if let Some(i) = value {
            self.read(i);
        }
    }

    fn handler_output(&mut self, value: Option<usize>) {
        self.bit(value.is_some());
        if let Some(i) = value {
            self.write(i);
        }
    }

    fn handler_hidden(&mut self, hidden: &[(usize, usize)]) {
        self.num(hidden.len());
        for &(op, owner) in hidden {
            self.num(op);
            self.pc(owner);
        }
    }

    fn handler_guards(&mut self, guards: &[usize]) {
        self.num(guards.len());
        for &key in guards {
            self.num(key);
        }
    }

    pub(super) fn handler(
        &mut self,
        op: &crate::recursive::branch::handlers::Op,
        steps: &[Step],
    ) -> Result<(), &'static str> {
        match op {
            Control::Enter(h) | Control::Procedure(h) => {
                if h.collect.is_some() {
                    return Err("handler-collect");
                }
                self.tag(if matches!(op, Control::Enter(_)) {
                    "enter"
                } else {
                    "procedure"
                });
                self.bit(h.snapshot);
                self.bound(h.first);
                self.bound(h.body_end);
                self.num(h.initial.len());
                for (n, &src) in h.initial.iter().enumerate() {
                    self.handler_input(src);
                    self.write(h.body_end.checked_add(n).ok_or("handler-initial")?);
                }
                self.bound(h.limit);
                self.bound(h.extent);
                self.handler_input(h.value);
                self.handler_output(h.out);
                self.pc(h.after);
                self.num(h.clauses.len());
                for clause in &h.clauses {
                    self.num(clause.operation);
                    self.handler_output(clause.payload);
                    self.pc(clause.entry);
                }
            }
            Control::Yield(owner) => {
                self.tag("yield");
                self.pc(*owner);
            }
            Control::Pass(owner) => {
                self.tag("pass");
                self.pc(*owner);
            }
            Control::Finish { owner, result } => {
                self.tag("finish");
                self.pc(*owner);
                self.handler_input(*result);
            }
            Control::Perform(q) => {
                // This hint only appears after the VM validation pass.
                if q.evidence.is_some() {
                    return Err("handler-evidence");
                }
                #[cfg(test)]
                if q.origin.is_some() {
                    return Err("handler-test-origin");
                }
                self.tag("perform");
                self.num(q.operation);
                self.handler_input(q.payload);
                self.handler_output(q.reply);
                match q.host {
                    None => self.tag("no-host"),
                    Some(HostOp::Write) => self.tag("host-write"),
                    Some(HostOp::Raise(message)) => {
                        self.tag("host-raise");
                        self.text(message.to_owned());
                    }
                    _ => return Err("handler-host"),
                }
                self.handler_guards(&q.protected);
                self.num(q.hidden.len());
                for &id in q.hidden.iter() {
                    self.pc(id);
                }
                self.num(q.installations.len());
                for &(owner, slot, parent) in q.installations.iter() {
                    self.pc(owner);
                    self.read(slot);
                    self.num(usize::try_from(parent).map_err(|_| "handler-parent")?);
                }
            }
            Control::Invoke(c) => {
                self.tag("invoke");
                self.pc(c.owner);
                self.num(c.args.len());
                for &(to, from) in &c.args {
                    self.write(to);
                    self.read(from);
                }
                self.write(c.dest);
                self.num(c.between.len());
                for &id in &c.between {
                    self.pc(id);
                }
                self.handler_hidden(&c.hidden);
                self.num(c.protection.len());
                for (op, guards) in &c.protection {
                    self.num(*op);
                    self.handler_guards(guards);
                }
            }
            Control::BeginReply { end, passage } => {
                if passage.is_some() {
                    return Err("handler-passage");
                }
                self.tag("begin-reply");
                self.pc(*end);
            }
            Control::Resume {
                owner,
                source,
                between,
                hidden,
                answer,
                dest,
                wrap,
                after,
                args,
            } => {
                if after.is_some() {
                    return Err("handler-after");
                }
                self.tag("resume");
                self.pc(*owner);
                self.handler_input(*source);
                self.num(between.len());
                for frame in between.iter() {
                    self.pc(frame.handler);
                    self.handler_guards(&frame.scopes);
                }
                self.handler_hidden(hidden);
                self.handler_input(*answer);
                self.handler_output(*dest);
                self.bit(*wrap);
                self.num(args.len());
                for &i in args.iter() {
                    self.read(i);
                }
            }
            Control::Closing(c) => {
                self.tag("closing");
                self.closing(c, steps)?;
            }
            Control::List(_) => return Err("handler-list"),
        }
        Ok(())
    }
}

impl Encode<'_> {
    fn closing(&mut self, c: &Closing, steps: &[Step]) -> CheckTape {
        match c {
            Closing::Json(_) => return Err("closing-json"),
            Closing::AppendChildren { parts, to } => {
                self.tag("append-children");
                for &i in parts.iter().flatten() {
                    self.read(i)
                }
                self.write(*to);
            }
            Closing::EmptyItems { to } => {
                self.tag("empty-items");
                self.write(*to)
            }
            Closing::StoreItem { array, index, from } => {
                self.tag("store-item");
                self.read(*array);
                self.write(*array);
                self.handler_input(*index);
                self.read(*from)
            }
            Closing::Index { array, index, to } => {
                self.tag("item-index");
                self.read(*array);
                self.read(*index);
                self.write(*to)
            }
            Closing::Select {
                from,
                cases,
                to,
                grant,
                tail_owner,
                ..
            } => {
                if grant.is_some() || tail_owner.is_some() {
                    return Err("closing-grant");
                }
                self.tag("select-closure");
                self.read(*from);
                self.num(cases.len());
                for &(tag, slot) in cases.iter() {
                    self.pc(tag);
                    self.read(slot)
                }
                self.write(*to)
            }
            Closing::Route { from, tags, target } => {
                self.tag("route");
                self.read(*from);
                self.num(tags.len());
                for &tag in tags {
                    self.pc(tag)
                }
                self.pc(*target);
            }
            Closing::Pack { layout, .. } | Closing::Recipe { layout } => {
                if let Closing::Pack { to, .. } = c {
                    self.tag("pack-closure");
                    self.write(*to)
                } else {
                    self.tag("recipe")
                }
                self.num(layout.len());
                for &src in layout {
                    match src {
                        Source::Cell(i) => self.read(i),
                        Source::Answer(pc) => self.pc(pc),
                    }
                }
            }
            Closing::Make { tag, to } => {
                self.tag("make");
                self.pc(*tag);
                self.write(*to)
            }
            Closing::Open {
                from,
                tag,
                other,
                first,
                hit,
            } => {
                self.tag("open");
                self.read(*from);
                self.pc(*tag);
                self.num(other.len());
                for &t in other {
                    self.pc(t)
                }
                // The first capture may be the end boundary for a nullary pack.
                self.bound(*first);
                let Some(Step::Handler(op)) = steps.get(*tag) else {
                    return Err("open-tag");
                };
                let Control::Closing(Closing::Pack { layout, .. } | Closing::Recipe { layout }) =
                    op.as_ref()
                else {
                    return Err("open-layout");
                };
                self.num(layout.len());
                for i in 0..layout.len() {
                    self.write(first.checked_add(i).ok_or("open-overflow")?)
                }
                self.handler_output(*hit)
            }
        }
        Ok(())
    }
}
