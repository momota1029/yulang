//! Test-only recording of lexical guards at actual VM crossings.
use super::Intervening;
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

/// Share a single SCC pass across all the rows generalised from that pass.
/// Rows with the same graph and different observed answers are all retained.
#[derive(Default)]
pub(crate) struct Report {
    lines: BTreeSet<String>,
    passes: BTreeMap<Rc<str>, BTreeSet<String>>,
}

impl Report {
    pub(crate) fn insert(&mut self, line: String) {
        self.lines.insert(line);
    }

    pub(crate) fn pass(&mut self, data: String) -> Rc<str> {
        let key: Rc<str> = data.into();
        self.passes.entry(key.clone()).or_default();
        key
    }

    pub(crate) fn project(&mut self, pass: &Rc<str>, row: String) {
        self.passes.get_mut(pass).unwrap().insert(row);
    }

    pub(crate) fn finish(mut self) -> BTreeSet<String> {
        for (pass, rows) in self.passes {
            let rows = rows.into_iter().collect::<Vec<_>>().join(", ");
            self.lines
                .insert(format!("Yulang.GraphReplay.check {pass} [{rows}] = true"));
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
