//! A save often follows a successful edit with no change to the input.
//! Keep the linked tree for that edit until the next edit or save. There
//! is no need to rebuild the editor's index to prepare the CLI image.
use super::*;
use crate::effect::nominal::syntax::script::{Entry, Reuse, cache, cps};

pub(in super::super) struct Pending {
    path: PathBuf,
    text: Arc<str>,
    surface: Surface,
    link: Link,
}

impl Session {
    pub(in super::super) fn remember(
        &mut self,
        path: &Path,
        text: Arc<str>,
        surface: Surface,
        link: Link,
    ) {
        self.pending = Some(Box::new(Pending {
            path: path.into(),
            text,
            surface,
            link,
        }));
    }

    /// Keep the current analysis only when its saved inputs still match.
    /// Any failed comparison requests a fresh analysis from the caller.
    #[doc(hidden)]
    pub fn save_current(&mut self, path: &Path, text: &Arc<str>) -> bool {
        let Some(pending) = self.pending.take() else {
            return false;
        };
        if path != pending.path || !Arc::ptr_eq(text, &pending.text) {
            return false;
        }
        let Some(request) = cache::Request::new(path, text) else {
            return false;
        };
        if request.current(&pending.link).is_none() {
            return false;
        }
        if request.published() {
            return true;
        }
        let Some(headers) = &self.headers else {
            return false;
        };
        let lib = Prelude::standard().expect("standard prelude");
        let mut pass = headers.pass.next();
        pass.entry_functions = headers.pass.entry_functions;
        let mut image = None;
        let members = Members::inspect(&pending.surface.root);
        let target = cps::Target::Prefer(&mut image);
        let link = Some(pending.link);
        let entry = Entry::new(Some(path), Some(text));
        let compiled = lib.compile_body(
            pending.surface,
            &link,
            &entry,
            false,
            Some(Inspection::Editor(None, &members, Some(target))),
            None,
            Some(Reuse::Editor(&mut pass)),
        );
        if compiled.is_err() {
            return false;
        }
        if entry.warnings.borrow().is_empty()
            && let (Some(link), Some(image)) = (link, image)
        {
            let _ = request.publish(&link, &image);
        }
        true
    }
}
