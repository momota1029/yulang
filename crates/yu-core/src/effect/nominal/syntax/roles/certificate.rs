//! Mirror the parsed nodes for ScriptMethodPermission. Preserve all
//! children in source order. Lean must compute the polarity by itself.
use super::super::Prelude;
use super::{Cause, K, Node, identifier, permissions};
use std::fmt::Write;

fn tree(node: &Node, labels: &[String]) -> String {
    let kind = match node.kind() {
        K::TypeExpression => ".expr".into(),
        K::TypeArrowTail => ".tail".into(),
        K::BracketRow => {
            let (mut fixed, mut slots) = (vec![], vec![]);
            for entry in node.children() {
                let name = identifier(&entry).unwrap();
                if let Some(i) = labels.iter().position(|s| s == &name) {
                    slots.push(i);
                } else {
                    assert_eq!(name, "ask");
                    fixed.push(0);
                }
            }
            format!("(.row {fixed:?} {slots:?})")
        }
        _ => ".other".into(),
    };
    let children = node
        .children()
        .map(|c| tree(&c, labels))
        .collect::<Vec<_>>();
    format!("(.node {kind} [{}])", children.join(","))
}

pub(in super::super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace PermissionChecks\nopen MethodPermission\n");
    // These verdicts cover *only* permission independence. Some signatures
    // have other obligations that the script specializer cannot yet solve.
    for (i, (ty, valid)) in [
        ("'k -> value", true),
        ("'k -> [effects] value", true),
        ("'k [ask] -> [effects, audit] value", true),
        ("'k [effects] -> value", false),
        ("'k [ask, effects] -> [effects] value", false),
        ("('k -> [effects] value) -> value", false),
        ("'k -> value [audit] -> value", false),
        ("('k [effects] -> value) -> value", true),
        ("(('k [effects] -> value) -> value) -> value", false),
        ("(('k -> [audit] value) -> value) -> value", true),
        ("('k [effects] -> [audit] value) -> value", false),
        ("'k -> [effects] value -> [audit] value", true),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!(
            "role Pick 'c 'k:
    type value
    type audit
    our c.pick: {ty}
    type effects"
        );
        let root = prelude.parse(text.into()).unwrap();
        let labels = root
            .descendants()
            .filter(|n| n.kind() == K::TypeDeclaration)
            .map(|n| identifier(&n).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(labels, ["value", "audit", "effects"]);
        let mut annotations = root
            .descendants()
            .filter(|n| n.kind() == K::PatternTypeAnnotation);
        let node = annotations.next().unwrap();
        assert!(annotations.next().is_none());
        let names = labels.iter().cloned().collect();
        let result = permissions(&node, &names).map_err(|e| e.cause);
        let actual = result.is_ok();
        assert_eq!(
            result,
            if valid {
                Ok(())
            } else {
                Err(Cause::InvalidHandler)
            },
            "{ty}"
        );
        let (negation, rule) = if valid {
            ("", "exact_tree")
        } else {
            ("¬ ", "rejected")
        };
        let syntax = tree(&node, &labels);
        writeln!(
            proof,
            "def t{i} : MethodPermission.Tree := {syntax}
theorem verdict{i} : accepts t{i} = some {actual} := by
  simp only [accepts,t{i},MethodPermission.count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  decide +kernel
theorem permission{i} : {negation}Independent t{i} := ({rule} t{i}).mp verdict{i}
#print axioms permission{i}"
        )
        .unwrap();
    }
    proof.push_str("end PermissionChecks\n");
}
