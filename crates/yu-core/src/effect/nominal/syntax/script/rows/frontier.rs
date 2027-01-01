//! Revisit a captured alias before specializing the first client of a
//! function that reads it. A retry at EOF could publish the right type
//! after executing with the wrong dictionary.
//!
//! CaptureFrontier.solve_iff. Edges point from a reader to the
//! definition it uses. Initializers are one-based so zero means "no
//! known pending capture". This schedules ordinary inference, it never
//! supplies missing premises or initializes a value.

use super::*;
use crate::effect::nominal::syntax::modules;

fn cuts(graph: &[Vec<usize>], need: &[usize]) -> Vec<usize> {
    let mut ready = vec![0; graph.len()];
    for group in CallOrder::new(graph, None).iter() {
        let members = group.as_ref();
        // Every internal entry is still zero. Only earlier SCCs can
        // supply an external time. Publish after the complete reduction.
        let mut cut = 0;
        for &i in members {
            cut = cut.max(need[i]);
            for &j in &graph[i] {
                cut = cut.max(ready[j]);
            }
        }
        for &i in members {
            ready[i] = cut;
        }
    }
    #[cfg(test)]
    tests::record(graph, need, &ready);
    ready
}

impl Driver<'_> {
    pub(in super::super) fn capture_frontier(
        &self,
        link: &modules::Link,
        headers: &linked::Headers<'_>,
    ) -> HashMap<usize, Vec<Rc<Definition>>> {
        let pending: Vec<_> = headers
            .definitions()
            .filter(|f| f.inferred.get().is_none())
            .collect();
        if pending.is_empty() {
            return HashMap::new();
        }
        let ids: HashMap<_, _> = pending
            .iter()
            .enumerate()
            .map(|(i, &f)| (Rc::as_ptr(f), i))
            .collect();
        let mut slots = None;
        let mut graph = vec![Vec::new(); pending.len()];
        let mut need = vec![0; pending.len()];
        for (i, &f) in pending.iter().enumerate() {
            for (token, value) in self.declaration_reads(f) {
                if let Some(v) = value {
                    if let Some(j) = v
                        .row_definition()
                        .and_then(|target| ids.get(&Rc::as_ptr(target)))
                    {
                        graph[i].push(*j);
                    }
                } else if let Some(key) = self.uninitialized_key(link, f.position, token)
                    && let Some(index) = slots.get_or_insert_with(|| link.binding_slots()).get(&key)
                {
                    need[i] = need[i].max(index + 1);
                }
            }
        }
        let mut out = HashMap::new();
        if need.iter().any(|&i| i != 0) {
            for (f, cut) in pending.into_iter().zip(cuts(&graph, &need)) {
                if let Some(index) = cut.checked_sub(1) {
                    out.entry(index).or_insert_with(Vec::new).push(f.clone());
                }
            }
        }
        out
    }

    // Use the same lexical lookup as dependency_at. Do not use spelling
    // or the position of the eventual call to choose a shadowed binding.
    fn uninitialized_key(
        &self,
        link: &modules::Link,
        position: Option<usize>,
        token: &bindings::Reference,
    ) -> Option<String> {
        let name = token.text();
        if let Some(root) = token.lookup_anchor(position, true) {
            return link
                .value_key(position, name, root, || self.globals.get(name).is_some())
                .ok()?
                .map(str::to_owned);
        }
        let site = token.token().parent()?;
        if let Some(head) = path_tail(&site) {
            let at = self.module_path(position, name, &site)?;
            let path: Vec<_> = std::iter::successors(Some(head), Node::next_sibling)
                .take_while(|n| n.kind() == K::PathTail)
                .collect();
            return at.path(&site, &path).ok();
        }
        link.value_key(position, name, &site, || self.globals.get(name).is_some())
            .ok()?
            .map(str::to_owned)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::BTreeSet;
    thread_local! {
        static TRACE: RefCell<Option<BTreeSet<String>>> = const {RefCell::new(None)};
    }

    pub(super) fn record(graph: &[Vec<usize>], need: &[usize], result: &[usize]) {
        TRACE.with_borrow_mut(|state| {
            let Some(log) = state.as_mut() else { return };
            let example = |xs: &[usize], ok| {
                format!("example : check #{graph:?} #{need:?} {xs:?} = {ok} := by decide +kernel\n")
            };
            log.insert(example(result, true));
            if let Some(i) = result.iter().position(|&cut| cut > 0) {
                let mut wrong = result.to_vec();
                wrong[i] -= 1;
                log.insert(example(&wrong, false));
                wrong[i] += 2;
                log.insert(example(&wrong, false));
            }
        });
    }

    #[test]
    fn check_dispatch_traces() {
        let prelude = Prelude::standard().unwrap();
        TRACE.with_borrow_mut(|state| *state = Some(BTreeSet::new()));
        for body in [
            "our read ()=alias {x:1,y:2.0}",
            "my step x=alias x\nour read ()=step {x:1,y:2.0}",
            "our read ()=step {x:1,y:2.0}\nmy step x=alias x",
            "my later=alias\nmy step x=alias x\nour read ()=if true: later {x:1,y:2.0} else: step {x:2,y:3.0}",
        ] {
            let source = format!(
                "role F 'a:
    type v
    our a.f: v
impl F int {{type v=bool; our x.f=true}}
impl F float {{type v=int; our x.f=99}}
my original p=(case just p.x: just n -> n, nil -> p.y).f
my alias=original
{body}
read ()"
            );
            prelude
                .compile_script(source.as_str().into())
                .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        }
        // Cycles need the latest external dependency, including on a
        // duplicated edge. An independent component may close earlier.
        assert_eq!(
            cuts(&[vec![1, 1], vec![0, 2], vec![], vec![]], &[3, 0, 7, 2]),
            [7, 7, 7, 2]
        );
        let log = TRACE.with_borrow_mut(|state| state.take().unwrap());
        assert!(log.iter().filter(|s| s.contains(" = true ")).count() >= 3);
        if let Some(path) = std::env::var_os("YULANG_FRONTIER_REPORT") {
            let mut out = String::from(
                "import Yulang.CaptureFrontier\nopen Yulang.UnifiedInference.SccProjection.CaptureFrontier\n",
            );
            out.extend(log);
            std::fs::write(path, out).unwrap();
        }
    }
}
