//! EqualityInputs.check_iff. Record the values and the additional
//! dictionary requests separately, before either traversal consumes them.
use super::*;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<Vec<(Report, bool)>>> = const { RefCell::new(None) };
}

#[derive(Debug)]
pub(super) struct Report {
    requests: Vec<(Id, Id)>,
    suppliers: Vec<(Id, Id)>,
    roots: Vec<Id>,
    structures: Vec<Id>,
    scalars: Vec<Id>,
    selected: Vec<Id>,
}

impl Report {
    pub(super) fn start(
        g: &Graph,
        incoming: &PortMap<Vec<Id>>,
        roots: &[Id],
        structured: &PortSet,
    ) -> Option<Self> {
        REPORTS.with_borrow(|rs| {
            rs.as_ref().map(|_| {
                let mut suppliers: Vec<_> = incoming
                    .iter()
                    .flat_map(|(&id, s)| s.iter().map(move |&j| (id, j)))
                    .collect();
                suppliers.sort_unstable();
                let mut structures: Vec<_> = structured.iter().copied().collect();
                structures.sort_unstable();
                Self {
                    requests: suppliers.clone(),
                    suppliers,
                    roots: roots.to_vec(),
                    structures,
                    scalars: g
                        .ports
                        .iter()
                        .enumerate()
                        .filter_map(|(i, p)| (p.lower != Bound::NEVER).then_some(i))
                        .collect(),
                    selected: Vec::new(),
                }
            })
        })
    }

    pub(super) fn request(&mut self, id: Id, additional: &[Id]) {
        self.requests.extend(additional.iter().map(|&v| (id, v)));
    }

    pub(super) fn select(&mut self, selected: &[Id]) {
        self.selected.extend_from_slice(selected);
        self.selected.sort_unstable();
    }

    pub(super) fn finish(self, conflict: bool) {
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().push((self, conflict)));
    }
}

#[test]
fn check_equality_inputs() {
    let lib = Prelude::standard().unwrap();
    let mut text = String::from("import Yulang.EqualityInputs\nopen Yulang.EqualityInputs\n");
    let mut altered = false;
    for (alt, cmp, bad) in [
        ("[n]", "x == x", true),
        ("(n,n)", "x == n", true),
        ("just n", "x == just n", true),
        ("[n]", "[x][0] == n", true),
        ("[n]", "n == n", false),
        ("[n]", "[n] == [n]", false),
        ("[n]", "[n][0] == n", false),
    ] {
        let src = format!("pub h (b:bool) (n:int)=\n    my x=if b: n else: {alt}\n    {cmp}\n42");
        REPORTS.set(Some(Vec::new()));
        let result = lib.inspect_script(src.clone().into());
        let reports = REPORTS.take().unwrap();
        assert_eq!(result.is_err(), bad, "{src}");
        assert!(!reports.is_empty(), "{src}");
        assert_eq!(reports.iter().any(|(_, c)| *c), bad, "{src}: {reports:?}");
        for (
            Report {
                requests,
                suppliers,
                roots,
                structures,
                scalars,
                selected,
            },
            conflict,
        ) in reports
        {
            let args = format!("{requests:?} {suppliers:?} {roots:?} {structures:?} {scalars:?}");
            writeln!(
                text,
                "example : check {args} {selected:?} {conflict} = true := by decide +kernel"
            )
            .unwrap();
            if conflict && !altered {
                assert!(!selected.is_empty());
                writeln!(
                    text,
                    "example : check {args} [] true = false := by decide +kernel"
                )
                .unwrap();
                writeln!(
                    text,
                    "example : check {args} {selected:?} false = false := by decide +kernel"
                )
                .unwrap();
                writeln!(text,"example : check {requests:?} {suppliers:?} {roots:?} {structures:?} [] {selected:?} true = false := by decide +kernel").unwrap();
                altered = true;
            }
        }
    }
    assert!(altered);
    if let Ok(path) = std::env::var("YULANG_EQUALITY_INPUTS") {
        std::fs::write(path, text).unwrap();
    }
}
