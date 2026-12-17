//! Test-only recording of lexical guards at actual VM crossings.
use super::Intervening;
use std::{cell::RefCell, collections::BTreeSet};

thread_local! {
    pub(crate) static REPORT: RefCell<Option<BTreeSet<String>>> = const { RefCell::new(None) };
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
