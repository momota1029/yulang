//! Test-only recording of lexical guards at actual VM crossings.
use super::Intervening;

mod search;
mod weights;
mod windows;
pub(super) use search::Search;
pub(crate) use search::SelectTrace;
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};
pub(super) use windows::Origin;

/// Share a single SCC pass across all the rows generalised from that pass.
/// Rows with the same graph and different observed answers are all retained.
#[derive(Default)]
pub(crate) struct Report {
    lines: BTreeSet<String>,
    covered: BTreeSet<&'static str>,
    passes: BTreeMap<Rc<str>, BTreeSet<String>>,
}

impl Report {
    pub(crate) fn cover(&mut self, name: &'static str, used: bool) {
        if used {
            self.covered.insert(name);
        }
    }

    pub(crate) fn take_coverage(&mut self) -> BTreeSet<&'static str> {
        std::mem::take(&mut self.covered)
    }

    pub(crate) fn require(&self, names: &[&str]) {
        for &name in names {
            assert!(self.covered.contains(name), "no observed {name}");
        }
    }

    pub(crate) fn insert(&mut self, line: String) {
        self.lines.insert(line);
    }

    pub(crate) fn pass(&mut self, data: String) -> Rc<str> {
        self.covered.insert("propagation");
        self.group(format!("Yulang.GraphReplay.check {data}"))
    }

    pub(crate) fn group(&mut self, prefix: String) -> Rc<str> {
        let key: Rc<str> = prefix.into();
        self.passes.entry(key.clone()).or_default();
        key
    }

    pub(crate) fn project(&mut self, pass: &Rc<str>, row: String) {
        self.passes.get_mut(pass).unwrap().insert(row);
    }

    pub(crate) fn finish(mut self) -> BTreeSet<String> {
        for (pass, rows) in self.passes {
            let rows = rows.into_iter().collect::<Vec<_>>().join(", ");
            self.lines.insert(format!("{pass} [{rows}] = true"));
        }
        self.lines
    }
}

thread_local! {
    pub(crate) static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(super) fn frame(frame: &Intervening, protected: &[usize], blocked: bool) {
    REPORT.with_borrow_mut(|report| {
        if let Some(lines) = report {
            lines.insert(format!(
                "checkBlock {:?} {protected:?} = {blocked}",
                frame.scopes
            ));
        }
    });
}

pub(crate) fn permission(grant: &crate::effect::call::Permission) -> String {
    use crate::effect::call::Permission;
    match grant {
        Permission::Glob => "none".to_owned(),
        Permission::Hidden => "some []".to_owned(),
        Permission::Only(keys) => format!("some {keys:?}"),
    }
}
