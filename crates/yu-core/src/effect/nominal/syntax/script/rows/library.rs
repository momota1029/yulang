//! Fixed prelude modules have stable declaration order and nominal IDs.
//! Reuse their closed interfaces, never the importing image's syntax or cells.
use super::*;
use std::sync::OnceLock;

// Both a checked primitive and a restored local scalar signature
// start with empty application rows and no latent obligations.
impl ArrowRows {
    pub(super) fn pure_application() -> Self {
        Self {
            block_document: false,
            output_record_presence: None,
            last: None,
            replay: None,
            arguments: Box::default(),
            named_input: false,
            result: Vec::new(),
            families: Box::default(),
            packets: Box::default(),
            repeated: Box::default(),
            suffixes: Box::default(),
        }
    }
}

impl Scheme {
    pub(super) fn checked_scalar(
        inputs: &[Base],
        output: Base,
        dispatch: Box<graph::representations::Bindings>,
    ) -> Arc<Self> {
        let mut ty = Ty::Output(Vec::new(), Bound::scalar(output));
        for (id, &operand) in inputs.iter().enumerate().rev() {
            ty = Ty::Arrow(
                Arc::new(Ty::Input(id, Some(Bound::scalar(operand)))),
                Arc::new(ArrowRows::pure_application()),
                Arc::new(ty),
            );
        }
        Arc::new(Self::scalar_function(ty, Some(dispatch), Box::default()))
    }

    #[cfg(test)]
    pub(in super::super) fn compare_scalar(name: &str, built: Arc<Scheme>, checked: Arc<Scheme>) {
        let mut built = Arc::try_unwrap(built).unwrap();
        let mut checked = Arc::try_unwrap(checked).unwrap();
        let dispatch = built.dispatch.take().unwrap();
        dispatch.check_scalar(&checked.dispatch.take().unwrap());
        // The remaining fields include the complete arrows, diagnostic
        // evidence and obligations. None contain unordered maps here.
        assert_eq!(format!("{built:?}"), format!("{checked:?}"), "{name}");
    }

    pub(super) fn scalar_function(
        ty: Ty,
        dispatch: Option<Box<graph::representations::Bindings>>,
        demands: Box<[(Id, graph::DemandSite)]>,
    ) -> Self {
        Self {
            program: Default::default(),
            ty,
            dispatch,
            demands,
            result_requirements: None,
            higher: None,
            constructor_demands: None,
            error_lifts: Box::default(),
            live_variables: false,
            pure_rows: Vec::new(),
            callback_sources: Box::default(),
            fresh_callbacks: Box::default(),
            scalar_bindings: Box::default(),
            stored: None,
            captures: None,
            weak_names: Box::default(),
            value_record_presence: None,
            elements: Requirements::All(Vec::new()),
            displays: Vec::new(),
            arithmetic: Vec::new(),
            orders: Vec::new(),
            forwarding: None,
            saved: None,
            has_origins: false,
            template: None,
            // Observers of fresh solves are not part of a driver interface.
            #[cfg(test)]
            collector_report: None,
            #[cfg(test)]
            guard_report: None,
            #[cfg(test)]
            fold_report: None,
            #[cfg(test)]
            index_report: None,
            #[cfg(test)]
            loop_report: None,
            #[cfg(test)]
            state_report: None,
            #[cfg(test)]
            reply_report: None,
            #[cfg(test)]
            exchange_report: None,
            #[cfg(test)]
            local_report: None,
            #[cfg(test)]
            family_report: None,
            #[cfg(test)]
            multiplicity_report: None,
            #[cfg(test)]
            guard_syntax: None,
            #[cfg(test)]
            callback_state: None,
            #[cfg(test)]
            transfers: None,
            #[cfg(test)]
            context_report: None,
            #[cfg(test)]
            sequence: None,
            #[cfg(test)]
            shared_report: None,
            #[cfg(test)]
            branches_report: None,
            #[cfg(test)]
            dictionary_report: None,
            #[cfg(test)]
            arithmetic_report: None,
        }
    }
}

#[derive(Default)]
pub(in super::super::super) struct LibrarySchemes {
    #[cfg(not(target_family = "wasm"))]
    pub(super) programs: Arc<checkpoint::ProgramImages>,
    pub(in super::super) console: LibraryCache,
    pub(in super::super) junction: LibraryCache,
    pub(in super::super) nondet: LibraryCache,
    pub(in super::super) parse: LibraryCache,
    pub(in super::super) parse_private: LibraryCache,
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
    sites: Box<[Site]>,
}

// A parameter pattern can own a list layout just like a local binding.
// Use the same traversal both to save indices and to rebind a fresh tree.
fn library_sites(f: &Definition) -> impl Iterator<Item = Node> + '_ {
    f.params
        .iter()
        .filter_map(|p| match p {
            Param::Unit => None,
            Param::Pattern { node, .. } => Some(node.descendants()),
        })
        .flatten()
        .chain(f.body.descendants())
}

// Positions in the immutable declaration are stable across syntax trees. A cell
// can have both a scalar representation and a list layout. Never retain a
// syntax node, a capture, or a driver-local layout in the shared prelude.
struct Site {
    index: usize,
    display: bool,
    float: Option<bool>,
    columns: Option<PortableColumns>,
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
                let mut nodes = library_sites(f).enumerate();
                for site in &export.sites {
                    let (_, node) = nodes.find(|(i, _)| *i == site.index).expect("library site");
                    if site.display {
                        self.decisions.display_plans.insert(node.clone());
                    }
                    if let Some(float) = site.float {
                        self.decisions.float_cells.insert(node.clone(), float);
                    }
                    if let Some(plan) = &site.columns {
                        self.decisions.column_plans.insert(node, plan.bind());
                    }
                }
            }
            return Ok(());
        }

        let local = self.local_plan_count();
        let mut displays = self.decisions.display_plans.len();
        let mut floats = self.decisions.float_cells.len();
        let mut lists = self.decisions.column_plans.len();
        self.solve_groups(group, &mut Schedule::default())?;
        if local != self.local_plan_count() {
            return Ok(());
        }
        let exports = group
            .iter()
            .map(|f| {
                let scheme = f.inferred.get()?;
                if scheme.captures.is_some() || scheme.stored.is_some() {
                    return None;
                }
                let mut sites = Vec::new();
                for (index, node) in library_sites(f).enumerate() {
                    let display = self.decisions.display_plans.contains(&node);
                    let float = self.decisions.float_cells.get(&node).copied();
                    let columns = self
                        .decisions
                        .column_plans
                        .get(&node)
                        .and_then(ColumnPlan::portable);
                    if display || float.is_some() || columns.is_some() {
                        displays += usize::from(display);
                        floats += usize::from(float.is_some());
                        lists += usize::from(columns.is_some());
                        sites.push(Site {
                            index,
                            display,
                            float,
                            columns,
                        });
                    }
                }
                Some(Export {
                    scheme: scheme.clone(),
                    recursive: f.recursive.get(),
                    sites: sites.into_boxed_slice(),
                })
            })
            .collect::<Option<Box<[_]>>>();
        // Every new decision must be relocatable. A captured, nested or
        // open layout still uses normal inference on the next build.
        if let Some(exports) = exports
            && displays == self.decisions.display_plans.len()
            && floats == self.decisions.float_cells.len()
            && lists == self.decisions.column_plans.len()
        {
            let _ = cache.0.set(exports);
        }
        Ok(())
    }

    pub(super) fn plan_count(&self) -> usize {
        self.local_plan_count()
            + self.decisions.display_plans.len()
            + self.decisions.column_plans.len()
    }

    fn local_plan_count(&self) -> usize {
        self.decisions.local_groups.len()
            + self.decisions.call_plans.len()
            + self.decisions.field_checks.len()
            + self.decisions.reference_checks.len()
            + self.decisions.enum_lists.len()
            + self.decisions.top_lists.len()
            + self.decisions.top_cells.len()
            + self.decisions.construction_casts.len()
            + self.decisions.binding_arrows.len()
            + self.decisions.buffered_plans.len()
            + self.decisions.method_plans.len()
            + self.decisions.representations.len()
            + self.decisions.representation_calls.len()
            + self.decisions.fixed_roles.len()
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

#[test]
fn cached_line_readers_capture_the_path_in_the_current_image() {
    let lib = Prelude::load_standard().unwrap();
    for name in ["/one", "/two"] {
        let src = format!(
            r#"my p = std::text::path::of_bytes (std::text::str::to_bytes {name:?})
my supply (x: [_] _) = catch x:
    std::io::file::file::read_chunk (path,start,size), k ->
        if start == 0: supply: k (result::ok (path.show,4))
        else: supply: k (result::ok ("",start))
    v -> v
supply: std::io::file::fold_lines p [] (\xs line -> xs + [line])"#
        );
        let program = lib.compile_script(src.into()).unwrap();
        assert!(lib.schemes().file.0.get().is_some());
        assert_eq!(
            program.run(&mut Vec::new(), 100).unwrap(),
            [format!("[{name:?}]")]
        );
    }
}

#[test]
fn cached_library_cells_use_the_current_file_and_config_trees() {
    let lib = Prelude::load_standard().unwrap();
    // Populate the prelude via the public inspection path. Inspect the
    // rebound decisions before code generation consumes the new driver.
    lib.inspect_script("our read p = std::text::config::load p".into())
        .unwrap();
    assert!(lib.schemes().file.0.get().is_some());
    assert!(lib.schemes().config.0.get().is_some());

    let mut d = lib.driver().unwrap();
    d.load_library("std::text::config").unwrap();
    d.effects.catalog.link_errors().unwrap();
    d.infer_local_libraries(true).unwrap();
    // The parameter binding has a list layout but no scalar cell.
    for (path, name, float) in [
        ("std::io::file", "pending:list str", None),
        ("std::io::file", "$pending", Some(false)),
        ("std::text::config", "$names", Some(false)),
    ] {
        let (node, plan) = d
            .decisions
            .column_plans
            .iter()
            .find(|(node, _)| node.text() == name)
            .expect("cached scalar list");
        assert_eq!(
            node.ancestors().last().as_ref(),
            Some(&d.bundled.loaded[path])
        );
        assert_eq!(d.decisions.float_cells.get(node).copied(), float, "{name}");
        assert!(matches!(plan.closed_item(), Some(lists::RowShape::Leaf)));
    }
}
