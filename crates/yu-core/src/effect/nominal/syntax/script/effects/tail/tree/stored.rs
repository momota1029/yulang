//! Read the two table roots from the actual transfer. Handles are
//! local to one compiler pass, only the declaration crosses passes.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Family = (usize, usize);
thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<(usize,Family,Family)>>> = const { RefCell::new(None) };
}

impl Driver<'_> {
    pub(in super::super::super) fn observe_tree_item(
        &self,
        owner: usize,
        from: usize,
        dest: usize,
    ) {
        let descriptor = |slot| {
            let root = self.effects.origin(slot);
            let tree = &self.effects.trees[&root];
            let TreeFamily::Enum(id) = tree.owner else {
                unreachable!()
            };
            assert_eq!(tree.root, root);
            (id, root)
        };
        let source = descriptor(from);
        let target = descriptor(dest);
        assert_eq!(source.0, owner);
        assert_eq!(source, target);
        REPORTS.with_borrow_mut(|reports| {
            if let Some(rows) = reports {
                rows.insert((owner, source, target));
            }
        });
    }
}

#[test]
fn check_stored_trees() {
    let lib = Prelude::standard().unwrap();
    REPORTS.set(Some(BTreeSet::new()));
    for shape in ["{}", "(i,{})", "{id:i,x:{}}", "[{}]"] {
        let build = shape.replace("{}", "(if i==2: B::red i else: B::blue [B::red (i+3)])");
        let src = format!(
            r"enum B=red int|blue (list B)
my build i={build}
my xs=[1,2].map build
xs.fold 0 (\n _ -> n+1)"
        );
        lib.compile_script(src.into()).unwrap();
    }
    let rows = REPORTS.take().unwrap();
    assert!(!rows.is_empty());
    let mut proof = String::from("import Yulang.StoredTrees\nopen Yulang.StoredTrees\n");
    for (i, (declared, (a, r), (b, s))) in rows.into_iter().enumerate() {
        writeln!(
            proof,
            "example : check {declared} ⟨{a},{r}⟩ ⟨{b},{s}⟩ = true := by decide +kernel"
        )
        .unwrap();
        if i == 0 {
            for (x, y, z) in [
                (declared + 1, b, s),
                (declared, b + 1, s),
                (declared, b, s + 1),
            ] {
                writeln!(
                    proof,
                    "example : check {x} ⟨{a},{r}⟩ ⟨{y},{z}⟩ = false := by decide +kernel"
                )
                .unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_STORED_TREES") {
        std::fs::write(path, proof).unwrap();
    }
}
