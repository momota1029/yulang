//! Fixed prelude modules have stable declaration order and nominal IDs.
//! Reuse their closed interfaces, never the importing image's syntax or cells.
use super::*;
use std::sync::OnceLock;

#[derive(Default)]
pub(in super::super::super) struct LibrarySchemes {
    pub(in super::super) console: LibraryCache,
    pub(in super::super) junction: LibraryCache,
    pub(in super::super) nondet: LibraryCache,
    pub(in super::super) parse: LibraryCache,
    // Loading file registers bytes and path layouts before time.
    pub(in super::super) time: LibraryCache,
    pub(in super::super) time_after_path: LibraryCache,
    pub(in super::super) file: LibraryCache,
    pub(in super::super) config: LibraryCache,
}

#[derive(Default)]
pub(in super::super) struct LibraryCache(OnceLock<Box<[Export]>>);

struct Export {
    scheme: Arc<Scheme>,
    recursive: bool,
    display: Box<[rowan::TextRange]>,
}

impl Driver<'_> {
    pub(in super::super) fn infer_library(
        &mut self,
        group: &[Rc<Definition>],
        cache: Option<&LibraryCache>,
    ) -> Check<()> {
        let Some(cache) = cache else {
            return self.solve_groups(group, &mut Schedule::default());
        };
        if let Some(exports) = cache.0.get() {
            assert_eq!(group.len(), exports.len());
            for (f, export) in group.iter().zip(exports) {
                f.recursive.set(export.recursive);
                let _ = f.inferred.set(export.scheme.clone());
                for &range in &export.display {
                    let site = f
                        .body
                        .covering_element(range)
                        .into_node()
                        .expect("display site");
                    self.decisions.display_plans.insert(site);
                }
            }
            return Ok(());
        }

        let before = self.local_plan_count();
        let displays = self.decisions.display_plans.len();
        self.solve_groups(group, &mut Schedule::default())?;
        // If a library gains an image-local plan we cannot yet relocate,
        // leave its cache empty. Its normal SCC result is already installed.
        if before != self.local_plan_count() {
            return Ok(());
        }
        let exports = group
            .iter()
            .map(|f| {
                let scheme = f.inferred.get()?;
                if scheme.captures.is_some() || scheme.stored.is_some() {
                    return None;
                }
                let display = f
                    .body
                    .descendants()
                    .filter(|site| self.decisions.display_plans.contains(site))
                    .map(|site| site.text_range())
                    .collect();
                Some(Export {
                    scheme: scheme.clone(),
                    recursive: f.recursive.get(),
                    display,
                })
            })
            .collect::<Option<Box<[_]>>>();
        if let Some(exports) = exports
            && exports.iter().map(|e| e.display.len()).sum::<usize>()
                == self.decisions.display_plans.len() - displays
        {
            let _ = cache.0.set(exports);
        }
        Ok(())
    }

    pub(super) fn plan_count(&self) -> usize {
        self.local_plan_count() + self.decisions.display_plans.len()
    }

    fn local_plan_count(&self) -> usize {
        self.decisions.local_groups.len()
            + self.decisions.call_plans.len()
            + self.decisions.field_checks.len()
            + self.decisions.reference_checks.len()
            + self.decisions.column_plans.len()
            + self.decisions.buffered_plans.len()
            + self.decisions.method_plans.len()
            + self.decisions.representations.len()
            + self.decisions.representation_calls.len()
            + self.decisions.keyed_plans.len()
    }
}

#[test]
fn repeated_images_reuse_closed_schemes_but_rebind_display_sites() {
    let lib = Prelude::load_standard().unwrap();
    let check = || {
        let (program, types) = lib
            .inspect_script(
                "our choose xs = each xs
our pred xs = if any xs: 1 else: 0
say 42
5.say
((choose [1, 2]).list, pred [false,true])"
                    .into(),
            )
            .unwrap();
        assert_eq!(
            types[0].1.as_deref(),
            Some("'a -> [nondet] 'b where 'a: Fold(item = 'b)")
        );
        let mut stdout = Vec::new();
        assert_eq!(
            program.run(&mut stdout, 128).unwrap(),
            ["()", "()", "([1, 2], 1)"]
        );
        assert_eq!(stdout, b"42\n5\n");
        types
    };
    let cold = check();
    let schemes = lib.schemes();
    for cache in [&schemes.console, &schemes.junction, &schemes.nondet] {
        assert!(!cache.0.get().unwrap().is_empty());
    }
    assert_eq!(lib.driver().unwrap().decisions.display_plans.len(), 2);
    lib.compile_script("my each x = x\nmy any x = x\neach false".into())
        .unwrap();
    assert_eq!(cold, check());
}

#[test]
fn closed_host_interfaces_do_not_reuse_a_different_layout_prefix() {
    let lib = Prelude::load_standard().unwrap();
    let inspect = |s: &str| lib.inspect_script(s.into()).unwrap().1;
    let plain = "our stamp () = std::time::clock::now()";
    let both = "our stamp () = std::time::clock::now()\nour read p = std::io::file::read_text p";
    let cold = inspect(plain);
    let joint = inspect(both);
    assert_eq!(
        cold[0].1.as_deref(),
        Some("() -> [clock] std::time::instant")
    );
    assert_eq!(joint[0], cold[0]);
    assert_eq!(inspect(plain), cold);
    assert_eq!(inspect(both), joint);
    let s = lib.schemes();
    assert!(s.time.0.get().is_some(), "time");
    assert!(s.time_after_path.0.get().is_some(), "time after path");
    assert!(s.file.0.get().is_some(), "file");
    let config = "our read p = std::text::config::load p";
    let full = inspect(config);
    assert_eq!(
        full[0].1.as_deref(),
        Some("str -> [file, std::io::file::io_err] std::text::config::config")
    );
    assert!(s.config.0.get().is_some(), "config");
    assert_eq!(inspect(both), joint);
    assert_eq!(inspect(config), full);
    assert_eq!(
        inspect(&format!("{both}\nour load p = std::text::config::load p"))[2].1,
        full[0].1
    );
    assert!(
        lib.compile_script("our leak p = (std::text::config::parse p).entries".into())
            .is_err()
    );
}
