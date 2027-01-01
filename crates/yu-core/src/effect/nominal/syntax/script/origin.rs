//! A document can be drawn by a chain of imported renderers. Locate the
//! error before unwinding through any of them. Within a call an absent
//! source can still refer to the callee. Only at publication does an
//! absent source unambiguously designate the entry file.
use super::super::SourceFile;
use super::*;
use std::{
    cell::{OnceCell, RefCell},
    path::Path,
};

pub(super) struct Entry<'a> {
    pub(super) path: Option<&'a Path>,
    text: Option<&'a Arc<str>>,
    revision: OnceCell<SourceFile>,
    pub(super) warnings: RefCell<Vec<Warning>>,
    pub(super) run: Option<&'a rows::RunHeaders>,
}

impl<'a> Entry<'a> {
    pub(super) fn new(path: Option<&'a Path>, text: Option<&'a Arc<str>>) -> Self {
        Self {
            path,
            text,
            revision: OnceCell::new(),
            warnings: RefCell::default(),
            run: None,
        }
    }

    pub(super) fn source(&self, site: &Node) -> SourceFile {
        self.revision
            .get_or_init(|| {
                // A range edit may own just the updated tree. As in inspect_edit,
                // flatten only when there is no retained revision and an error
                // needs an identity while it crosses a module boundary.
                let text = self
                    .text
                    .cloned()
                    .unwrap_or_else(|| site.ancestors().last().unwrap().text().to_string().into());
                SourceFile(Arc::new((
                    self.path.map(Path::to_owned).unwrap_or_default(),
                    text,
                )))
            })
            .clone()
    }

    pub(super) fn publish(&self, mut error: Diagnostic) -> Diagnostic {
        // Even two files with identical text have distinct revision handles.
        if let (Some(file), Some(entry)) = (&error.source, self.revision.get())
            && Arc::ptr_eq(&file.0, &entry.0)
        {
            error.source = None;
        }
        error
    }
}

impl Driver<'_> {
    pub(super) fn document_origin(&self, site: &Node, mut error: Diagnostic) -> Diagnostic {
        if error.source.is_none() {
            error.source = match self.link.and_then(|link| link.source_of(site)) {
                Some(None) => self.entry.map(|entry| entry.source(site)),
                Some(child) => child,
                None => None,
            };
        }
        error
    }
}
