//! ParametricCasts.search_exact. Instantiate one source at a time.
//! The validity check bounds the size of every reachable type. Reuse
//! vertices across cycles, including equal-size rewrites.
use super::*;
use std::collections::HashSet;

pub(in super::super) struct Step {
    pub rule: Rc<Rule>,
    pub target: Term,
}

impl Casts {
    pub fn connects(&self, module: Module, from: &str, to: &str) -> bool {
        self.rules(module).is_some_and(|rules| {
            let (Some(start), Some(end)) = (rules.named(from), rules.named(to)) else {
                return false;
            };
            self.path(module, &start, &end).is_some()
        })
    }

    pub fn path(&self, module: Module, source: &Term, target: &Term) -> Option<Vec<Step>> {
        let rules = self.rules(module)?;
        // Membership wins before searching, including at a literal site.
        if source == target
            || !source.concrete()
            || !target.concrete()
            || matches!((&source.head, &target.head),
                (Head::Known(Constructor::Scalar(x)), Head::Known(Constructor::Scalar(y))) if x.below(*y))
        {
            return None;
        }
        let mut seen = HashSet::from([source.clone()]);
        let mut reached = vec![(source.clone(), None::<(usize, Rc<Rule>)>)];
        let mut i = 0;
        while i < reached.len() {
            let from = reached[i].0.clone();
            let mut hidden = None;
            for index in rules.starting(&from) {
                let rule = &rules.ordered[index];
                let Some(next) = rule.pattern.fire(&from) else {
                    continue;
                };
                if self.checking.as_ref() == Some(&rule.body) {
                    // A hidden outer edge cannot justify the shadowing declaration.
                    hidden = Some(next);
                    continue;
                }
                if hidden.as_ref() == Some(&next) || !seen.insert(next.clone()) {
                    continue;
                }
                if next == *target {
                    let mut path = vec![Step {
                        rule: rule.clone(),
                        target: next,
                    }];
                    while let Some((parent, edge)) = &reached[i].1 {
                        path.push(Step {
                            rule: edge.clone(),
                            target: reached[i].0.clone(),
                        });
                        i = *parent;
                    }
                    path.reverse();
                    return Some(path);
                }
                reached.push((next, Some((i, rule.clone()))));
            }
            i += 1;
        }
        None
    }
}
