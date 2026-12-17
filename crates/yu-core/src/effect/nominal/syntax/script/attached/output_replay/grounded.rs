//! Compare an original source demand with the published ports and the
//! key consumed during lowering. Lean computes the answer from the raw
//! graph. The table is reset at each compilation.
use super::super::{Base, Data, Node};
use std::{cell::RefCell, collections::HashMap};

type Ports = (usize, usize, usize);

fn address(site: &Node, (a, b, c): Ports) -> String {
    let range = site.text_range();
    let start = usize::from(range.start());
    let stop = usize::from(range.end());
    format!("⟨{a},{b},{c},{start},{stop}⟩")
}

#[derive(Default)]
struct Events {
    demands: HashMap<Node, String>,
    reads: HashMap<usize, String>,
    pending: HashMap<Node, (String, Ports, String)>,
}

thread_local! {
    static EVENTS: RefCell<Events> = RefCell::default();
}

pub(super) fn clear() {
    EVENTS.set(Events::default());
}

pub(in super::super::super) fn demand(site: &Node, ports: Ports) {
    super::observe(|_| {
        EVENTS.with_borrow_mut(|events| {
            events.demands.insert(site.clone(), address(site, ports));
        });
    });
}

// Called inside the observation of an immutable input wave.
pub(in super::super::super) fn read(input: usize, snapshot: &str, answer: &str) {
    EVENTS.with_borrow_mut(|events| {
        events.reads.insert(input, format!("{snapshot} {answer}"));
    });
}

pub(in super::super::super) fn emit(site: &Node, ports: Ports) {
    super::observe(|_| {
        EVENTS.with_borrow_mut(|events| {
            let source = events.demands[site].clone();
            let query = events.reads[&ports.1].clone();
            events.pending.insert(site.clone(), (source, ports, query));
        });
    });
}

pub(in super::super::super) fn consume(site: &Node, value: &Data) {
    super::observe(|log| {
        EVENTS.with_borrow(|events| {
            let (source, dest, query) = &events.pending[site];
            let Data::Inferred(_, Some(base)) = value else {
                panic!("missing solved dictionary input")
            };
            let addr = |ports| address(site, ports);
            let check = format!("Yulang.UnifiedInference.GroundedDispatch.check {query} {source}");
            log.cover("integer receiver", dest.0 == dest.1 && *base == Base::Int);
            log.cover("integer key", dest.0 != dest.1 && *base == Base::Int);
            log.cover("boolean receiver", dest.0 == dest.1 && *base == Base::Bool);
            log.cover("string receiver", dest.0 == dest.1 && *base == Base::Str);
            let result = format!("(some .{})", base.name());
            log.insert(format!("{check} {} {result} = true", addr(*dest)));
            log.insert(format!("{check} {} none = false", addr(*dest)));
            let wrong = (dest.0, dest.1, dest.2 + 1);
            log.insert(format!("{check} {} {result} = false", addr(wrong)));
        });
    });
}
