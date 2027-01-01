//! The first check pays no encoding cost. A second successful use of
//! the thread-local prefix can supply another thread of this prelude.
//! Only the initial prefix crosses threads. Every later cut runs as usual.
use super::*;
use std::sync::Mutex;

// Keep at most two program contexts per prelude, independently of the
// number of workers. Never retain a driver's Rc or a Rowan cursor here.
#[derive(Default)]
pub(in super::super::super::super) struct ProgramImages(Mutex<Vec<Entry>>);

struct Entry {
    context: Box<[u8]>,
    payload: Arc<[u8]>,
}

pub(in super::super) struct Workers {
    images: Arc<ProgramImages>,
    pub(in super::super) promote: Option<Owners>,
}

impl Workers {
    pub(in super::super) fn new(lib: &Prelude) -> Self {
        Self {
            images: lib.schemes().programs.clone(),
            promote: None,
        }
    }

    pub(super) fn read(&self, key: &Context, d: &Driver<'_>, owners: &Owners) -> Option<Saved> {
        // Context includes the ordered module IDs. These identify the
        // immutable program roots within the prelude that owns this table.
        let payload = {
            let entries = self.images.0.lock().ok()?;
            if entries.is_empty() {
                return None;
            }
            let context = postcard::to_stdvec(key).ok()?;
            entries
                .iter()
                .find(|entry| *entry.context == context)?
                .payload
                .clone()
        };
        // Rebind dispatch owners and syntax in private storage. The
        // ordinary Published::restore checks the whole group before install.
        decode(&payload, key, d, owners)
    }

    pub(in super::super) fn publish(self, key: &Context, saved: &Saved) {
        let Some(owners) = self.promote else { return };
        // Avoid repeatedly encoding an unsupported or oversized prefix.
        if !saved.local.replace(false) {
            return;
        }
        let Some(entry) = Entry::encode(key, &saved.first, &owners) else {
            return;
        };
        if let Ok(mut entries) = self.images.0.lock() {
            entries.retain(|old| old.context != entry.context);
            entries.truncate(CAPACITY - 1);
            entries.insert(0, entry);
        }
    }
}

impl Entry {
    fn encode(key: &Context, first: &Published, owners: &Owners) -> Option<Self> {
        const LIMIT: usize = 4 * 1024 * 1024;
        let context = postcard::to_stdvec(key).ok()?;
        let first = Stored::save(key, first)?;
        let external: Vec<_> = owners.iter().map(|(_, s)| s).collect();
        let steps: &[delayed::Stage] = &[];
        let payload = dispatch::encode(&external, || postcard::to_stdvec(&(&first, steps)).ok())?;
        if context.len().checked_add(payload.len())? > LIMIT {
            return None;
        }
        Some(Self {
            context: context.into(),
            payload: payload.into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_successfully_reused_prefix_crosses_threads() {
        // Exercise the first-stage build even in a distribution test.
        let lib = Prelude::load_standard().unwrap();
        let check = |arg: &str| {
            let input = format!("use std::stats::*\npub f x = mean [x,2]\nsay: f {arg}");
            lib.check_at(input.into(), None, true)
        };
        let images = &lib.schemes().programs.0;
        generate::TEST.replace(Some(Rc::from(&[][..])));
        let original = check("4").unwrap();
        assert!(images.lock().unwrap().is_empty());
        let issue = check("\"bad\"").unwrap_err();
        assert!(images.lock().unwrap().is_empty());
        check("8").unwrap();
        assert_eq!(images.lock().unwrap().len(), 1);
        generate::TEST.take();

        std::thread::scope(|scope| {
            let bad = scope.spawn(|| {
                generate::TEST.replace(Some(Rc::from(&[][..])));
                assert_eq!(check("\"bad\"").unwrap_err(), issue);
                assert!(INSTALLED.take() > 0);
                assert!(RECENT.with_borrow(Vec::is_empty));
            });
            let good = scope.spawn(|| {
                generate::TEST.replace(Some(Rc::from(&[][..])));
                let result = check("4").unwrap();
                assert_eq!(result, original);
                assert!(INSTALLED.take() > 0);
                assert_eq!(RECENT.with_borrow(Vec::len), 1);
                lib.check_at("use std::stats::series::*\nsay 1".into(), None, true)
                    .unwrap();
                assert_eq!(INSTALLED.take(), 0);
            });
            bad.join().unwrap();
            good.join().unwrap();
        });
    }

    #[test]
    #[ignore = "checks the complete stats and bioc libraries on new threads"]
    fn fresh_workers_rebind_real_standard_headers_and_public_types() {
        let lib = Prelude::load_standard().unwrap();
        let folder = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        generate::TEST.replace(Some(Rc::from(&[][..])));
        for name in ["stats/stationarity", "stats/regression", "bioc/pcatools"] {
            let path = folder.join(format!("{name}.yu"));
            let input: Arc<str> = std::fs::read_to_string(&path).unwrap().into();
            let check = || lib.check_at(input.clone(), Some(&path), true).unwrap();
            let original = check();
            check();
            std::thread::scope(|s| {
                s.spawn(|| {
                    generate::TEST.replace(Some(Rc::from(&[][..])));
                    let current = check();
                    let count = INSTALLED.take();
                    assert!(count > 0, "{name}");
                    assert_eq!(current, original);
                    eprintln!("{name} restored {count} solved headers");
                })
                .join()
                .unwrap();
            });
        }
    }
}
