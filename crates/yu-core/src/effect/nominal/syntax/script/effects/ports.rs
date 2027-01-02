//! Directed constraints on the parameters of visible operations (§5.1a).
//! A handler receives all payloads, but each answer must work at every
//! request. Keep those directions separate even for the same parameter.
use super::{catalog::Signature, *};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Pin {
    Slot(usize),
    Packet(usize),
    Center(usize),
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(super) struct Ends {
    payload: Option<Pin>,
    reply: Option<Pin>,
}

#[derive(Default)]
pub(super) struct Ports {
    count: usize,
    edges: Vec<(Pin, Pin)>,
    groups: HashMap<(usize, usize), Ends>,
}

impl Ports {
    fn center(&mut self, ty: Ty) -> Option<Pin> {
        matches!(ty, Ty::Param(_)).then(|| {
            let id = self.count;
            self.count += 1;
            Pin::Center(id)
        })
    }

    pub(super) fn fresh(&mut self, sig: &Signature) -> Ends {
        Ends {
            payload: self.center(sig.input),
            reply: self.center(sig.output),
        }
    }

    pub(super) fn group(&mut self, owner: usize, op: usize, sig: &Signature) -> Ends {
        if let Some(&ends) = self.groups.get(&(owner, op)) {
            return ends;
        }
        let ends = self.fresh(sig);
        if ends.payload.is_some() || ends.reply.is_some() {
            self.groups.insert((owner, op), ends);
        }
        ends
    }

    fn flow(&mut self, from: Option<Pin>, to: Option<Pin>) {
        if let (Some(a), Some(b)) = (from, to)
            && a != b
        {
            self.edges.push((a, b));
        }
    }

    pub(super) fn link(&mut self, sender: Ends, receiver: Ends) {
        self.flow(sender.payload, receiver.payload);
        self.flow(receiver.reply, sender.reply);
    }

    pub(super) fn request(&mut self, sig: &Signature, input: Port, output: Port) -> Ends {
        let pin = |ty: Ty, p: Port| {
            p.slot()
                .filter(|_| matches!(ty, Ty::Param(_)) && p.packet().is_none())
                .map(Pin::Slot)
        };
        let ends = Ends {
            payload: pin(sig.input, input),
            reply: pin(sig.output, output),
        };
        // A single 'a -> 'a request also has its local instantiation bound.
        if sig.input == sig.output {
            self.flow(ends.payload, ends.reply);
        }
        ends
    }

    pub(super) fn receive(&mut self, owner: usize, operation: usize, payload: Port) {
        if payload.packet().is_none()
            && let Some(&ends) = self.groups.get(&(owner, operation))
        {
            self.flow(ends.payload, payload.slot().map(Pin::Slot));
        }
    }

    pub(super) fn answer(&mut self, k: &Resumption, answer: Port) {
        if let Some(&ends) = self.groups.get(&(k.owner, k.operation)) {
            self.flow(answer.slot().map(Pin::Slot), ends.reply);
        }
    }
}

impl Effects {
    pub(super) fn route(&mut self, owner: usize, action: &[Occurrence], spec: &Template) {
        for &(op, _, _) in &spec.arms.operations {
            self.ports.group(owner, op, &self.catalog.ops[op]);
        }
        self.link_action(owner, action);
    }

    pub(super) fn link_action(&mut self, owner: usize, action: &[Occurrence]) {
        for q in action {
            if let Some(&group) = self.ports.groups.get(&(owner, q.operation))
                && !q.hidden.contains(&owner)
            {
                self.ports.link(q.ports, group);
            }
        }
    }
}

impl Driver<'_> {
    pub(in super::super) fn flow_count(&self) -> usize {
        self.effects.ports.edges.len()
    }

    // A scalar template has no relocation for packet or handler centers.
    // Keep unsupported edges visible so the recorder rejects the region.
    pub(in super::super) fn scalar_flows(
        &self,
        start: usize,
    ) -> impl Iterator<Item = Option<(usize, usize)>> + '_ {
        self.effects.ports.edges[start..]
            .iter()
            .map(|&(a, b)| match (a, b) {
                (Pin::Slot(from), Pin::Slot(to)) => Some((from, to)),
                _ => None,
            })
    }

    // A later return can widen the first return's scalar slot. The
    // destination's upper bound still constrains every incoming path.
    pub(in super::super) fn exit_flow(&mut self, from: usize, to: usize) {
        self.effects
            .ports
            .flow(Some(Pin::Slot(from)), Some(Pin::Slot(to)));
    }

    // An opaque packet may carry lists with different invariant
    // centers. Only the VM mask flows to a private capture slot.
    pub(in super::super) fn packet_list_flow(&mut self, from: usize, to: usize) {
        self.effects
            .ports
            .flow(Some(Pin::Slot(from)), Some(Pin::Packet(to)));
    }

    // Allocate after all handler windows close. Centers are solver cells
    // only, with no Eval instructions or entries in saved continuations.
    pub(in super::super) fn resolve_ports(&mut self, site: &Node) -> Check<Vec<(usize, usize)>> {
        let Ports { count, edges, .. } = std::mem::take(&mut self.effects.ports);
        let offset = self.cells.len();
        for _ in 0..count {
            self.pending(lists::center(&[]));
        }
        let index = |p| match p {
            Pin::Slot(i) | Pin::Packet(i) => i,
            Pin::Center(i) => offset + i,
        };
        let mut flow = Vec::with_capacity(edges.len());
        for (a, b) in edges {
            let (i, j) = (index(a), index(b));
            self.same_layout(i, j, site)?;
            if !matches!(b, Pin::Packet(_)) {
                self.list_links.push((i, j));
            }
            flow.push((i, j));
        }
        Ok(flow)
    }
}
