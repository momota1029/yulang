//! PreparedArms.trace. The table belongs to one driver after declaration
//! resolution. No subject, branch environment, or continuation survives.
use super::super::super::branch::decision::{Case, pattern::case_annotation};
use super::*;
use rustc_hash::FxHashMap;
use std::cell::OnceCell;

#[derive(Default)]
pub(in super::super) struct Branches {
    cases: FxHashMap<Node, Rc<Selection>>,
    pub(in super::super) catches: FxHashMap<Node, effects::Catch>,
}

impl Branches {
    pub(in super::super) fn start() -> Option<Self> {
        #[cfg(test)]
        if DIRECT.get() {
            return None;
        }
        Some(Self::default())
    }
}

pub(super) struct Selection {
    pub(super) case: Case,
    pub(super) choices: Vec<Node>,
    pub(super) unit: Option<labels::UnitArm>,
    list: OnceCell<bool>,
    typed: OnceCell<bool>,
}

impl Selection {
    pub(super) fn read(d: &Driver<'_>, n: &Node) -> Check<Self> {
        let case = Case::read(n)?;
        let mut choices = Vec::new();
        let unit = if case.label.is_some() {
            labels::unit_arm(&case, d.types_at(n), &d.lib.exports)
        } else {
            for pat in case
                .block
                .children()
                .filter(|a| a.kind() == K::CaseArm)
                .filter_map(|a| a.first_child())
            {
                if pat.descendants().any(|child| {
                    child.kind() == K::SymbolPattern
                        && patterns::choice_pattern_of(&child).as_ref() == Some(&pat)
                }) || patterns::has_nominal_payload_choice(&pat)
                {
                    choices.push(pat);
                }
            }
            None
        };
        Ok(Self {
            case,
            choices,
            unit,
            list: OnceCell::new(),
            typed: OnceCell::new(),
        })
    }

    pub(super) fn uses_list(&self) -> bool {
        *self
            .list
            .get_or_init(|| lists::pattern::uses_list(&self.case.block))
    }

    // Annotation diagnostics occur after checking the subject, and
    // only on paths that reach scalar or caller-frame dispatch.
    pub(super) fn typed(&self, d: &Driver<'_>) -> Check<bool> {
        if let Some(&typed) = self.typed.get() {
            return Ok(typed);
        }
        let mut typed = false;
        if self.case.label.is_none() {
            for arm in self
                .case
                .block
                .children()
                .filter(|n| n.kind() == K::CaseArm)
            {
                if let Some(pat) = arm.first_child() {
                    typed |= case_annotation(d.types_at(&pat), &pat)?.is_some();
                }
            }
        }
        let _ = self.typed.set(typed);
        Ok(typed)
    }
}

impl Driver<'_> {
    pub(super) fn case_plan(&mut self, n: &Node) -> Check<Rc<Selection>> {
        if let Some(plan) = self.branches.as_ref().unwrap().cases.get(n) {
            #[cfg(test)]
            CASE_HITS.update(|n| n + 1);
            return Ok(plan.clone());
        }
        let plan = Rc::new(Selection::read(self, n)?);
        self.branches
            .as_mut()
            .unwrap()
            .cases
            .insert(n.clone(), plan.clone());
        Ok(plan)
    }
}

#[cfg(test)]
thread_local! {
    static DIRECT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static CASE_HITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(in super::super) static CATCH_HITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reentry_keeps_the_current_retry_target_and_fresh_delimiters() {
        let lib = Prelude::standard().unwrap();
        let src = r#"my $seen=0
for i in 1..2:
    for j in 1..3:
        &seen=$seen+1
        if $seen == 1: redo
        if j == 2: next
        say (i,j)
for k in 1..4:
    if k == 3: last
    say k
say $seen"#;
        CASE_HITS.set(0);
        CATCH_HITS.set(0);
        let (script, _) = lib.inspect_at(src.into(), None).unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 4096).unwrap();
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "(1, 1)\n(1, 3)\n(2, 1)\n(2, 3)\n1\n2\n7\n"
        );
        assert!(CASE_HITS.get() >= 2);
        assert!(CATCH_HITS.get() >= 4);
    }

    #[test]
    fn compare_subjects_permissions_repeated_resumes_and_error_sites() {
        let lib = Prelude::standard().unwrap();
        for src in [
            "my f x = case x: true -> 1, false -> 2\nsay: (f true,f false)",
            "my f x = case x:\n    [a,..r] -> a\n    [] -> 0\nsay: (f [1],f [])",
            "my f x = case x: (a,b) -> (b,a)\nsay: (f (1,true),f (2,3))",
            "my f x = case x: (a: int) -> a\nsay: (f 2,f true)",
            "my f x = case x: true -> x\nsay: (f true,f 2)",
            "my f x = case missing x: (n: bad) -> n\nsay: f 1",
            "act ask:\n    our get: () -> int\nmy f x = (catch (ask::get()+x): ask::get(), k -> k 1 + k 2)\nsay: (f 2,f 3)",
            "act ask:\n    our get: () -> int\nmy f x = (catch (ask::get()+x): ask::get(), k -> k x)\nsay: (f 2,f false)",
            "act ask:\n    our get: () -> int\nmy f x = catch x:\n    ask::bad(), k -> k x\nsay: (f 2,f 3)",
            "act choice:\n    our weight: () -> int\nmy both (x: [_] _) = catch x:\n    choice::weight(), k -> both (k 1) + both (k 2)\n    n -> [n]\nsay: both (choice::weight() + choice::weight())",
            "for i in 1..3:\n    for j in 1..2:\n        if j==1: next\n        say (i,j)",
        ] {
            let run = |direct| {
                DIRECT.set(direct);
                let check = lib.check_at(src.into(), None, true);
                let result = lib.inspect_at(src.into(), None).map(|(script, types)| {
                    let mut out = Vec::new();
                    let status = script.run(&mut out, 4096);
                    (types, format!("{status:?}"), out)
                });
                (check, result)
            };
            assert_eq!(run(true), run(false), "{src}");
        }
    }
}
