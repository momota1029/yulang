use super::{
    Argument, Checked, Diagnostic, FieldError, K,
    declarations::Scope,
    entry,
    operators::{self, Infix},
    parse, scan_header, tokens, unsupported,
};
use crate::effect::field::Field;
use std::{
    collections::{HashMap, HashSet},
    sync::{Arc, Mutex, OnceLock},
};
use yu_syntax::{OperatorFixity, SyntaxEnvironment};

#[cfg(not(target_family = "wasm"))]
mod documentation;
mod imports;
#[cfg(not(target_family = "wasm"))]
pub(super) mod packed;

const PRELUDE: &str = include_str!("../../../../../../lib/std/prelude.yu");
const TESTING: &str = include_str!("../../../../../../lib/std/testing.yu");

/// Resolved exports, shared by every entry compiled against this module.
/// The bundled module uses exactly the same path as a supplied module.
#[derive(Clone, Default)]
pub struct Prelude {
    pub(super) render_site: Option<(&'static str, &'static str)>,
    pub(super) standard_entry: bool,
    pub(super) exports: Arc<Scope>,
    pub(super) standard_junction: bool,
    pub(super) standard_nondet: bool,
    pub(super) standard_fold: bool,
    pub(super) standard_index: bool,
    pub(super) standard_num: bool,
    pub(super) standard_cmp: bool,
    pub(super) standard_flow: bool,
    pub(super) testing: Option<rowan::GreenNode>,
    pub(super) bodies: Arc<operators::Bodies>,
    modules: Arc<Bundled>,
    pub(super) syntax: Arc<SyntaxEnvironment>,
    pub(super) projections: Arc<HashMap<String, String>>,
    pub(super) not: Arc<std::collections::HashSet<String>>,
    pub(super) escapes: Arc<Escapes>,
    pub(super) infix: Arc<HashMap<String, Infix>>,
}

// A parsed library depends on the importing prelude's operators.
// Share syntax and closed schemes only across identical declaration
// prefixes. User imports follow the standard console and control modules.
// Bindings, user operation IDs and VM cells are per image.
struct Bundled {
    implicit_values: OnceLock<HashMap<String, String>>,
    direct_exports: Mutex<HashMap<&'static str, Option<Arc<DirectExports>>>>,
    scripts: [OnceLock<Library>; ScriptModule::ALL.len()],
    trees: [OnceLock<rowan::GreenNode>; Module::ALL.len()],
    schemes: super::script::LibrarySchemes,
    fold_contract: OnceLock<HashMap<String, String>>,
    num_contract: OnceLock<()>,
    cmp_contract: OnceLock<()>,
    interfaces: super::script::text::Interfaces,
}

impl Default for Bundled {
    fn default() -> Self {
        Self {
            implicit_values: OnceLock::new(),
            direct_exports: Mutex::default(),
            scripts: [const { OnceLock::new() }; ScriptModule::ALL.len()],
            trees: [const { OnceLock::new() }; Module::ALL.len()],
            schemes: Default::default(),
            fold_contract: OnceLock::new(),
            num_contract: OnceLock::new(),
            cmp_contract: OnceLock::new(),
            interfaces: Default::default(),
        }
    }
}

// Bundled Yulang programs have their own lexical scope. Cache the syntax
// and the loading requirements, never the initialized values.
macro_rules! scripts {
    ($kind:ident; $($name:ident => $path:literal,)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        pub(super) enum $kind { $($name),* }

        impl $kind {
            const ALL: &'static [Self] = &[$(Self::$name),*];

            #[cfg(not(target_family = "wasm"))]
            pub(super) fn file(self) -> &'static str {
                match self { $(Self::$name => $path),* }
            }

            fn source(self) -> &'static str {
                match self {
                    $(Self::$name => include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/", $path))),*
                }
            }

            #[cfg(not(target_family = "wasm"))]
            fn tree(self) -> rowan::GreenNode {
                let image: &[u8] = match self {
                    $(Self::$name => include_bytes!(concat!(env!("OUT_DIR"), "/", stringify!($kind), "-", stringify!($name), ".cst"))),*
                };
                packed::restore(self.source(), image)
            }

            fn surface(self, lib: &Prelude) -> Result<super::surface::Surface, Diagnostic> {
                #[cfg(not(target_family = "wasm"))]
                if lib.standard_entry && lib.testing.is_some() {
                    let surface = super::surface::project_root(&self.tree(), self.source())?;
                    super::binders::exports(&surface.root)?;
                    return Ok(surface);
                }
                lib.surface(self.source().into())
            }
        }
    };
}
include!("../../../../build/mark_sources.rs");
include!("../../../../build/module_sources.rs");

pub(super) struct Library {
    pub root: rowan::GreenNode,
    pub programs: Vec<ScriptModule>,
    pub control_names: bool,
    pub needs_site_checks: bool,
    pub pattern_type_starts: Option<std::sync::Arc<[rowan::TextSize]>>,
    pub parser_actions: bool,
    pub args: bool,
    pub float_rows: bool,
    pub hdf5: bool,
    pub read_stream: bool,
    pub math: bool,
}

impl ScriptModule {
    pub(super) const MODULES: &'static [(&'static str, Self)] = &[
        ("std::mark::typeset", Self::Typeset),
        ("std::yumark::typeset", Self::Typeset),
        ("std::mark", Self::Mark),
        ("std::mark::table", Self::Table),
        ("std::mark::ams::theorem", Self::AmsTheorem),
        ("std::mark::bibliography", Self::Bibliography),
        ("std::mark::ams", Self::Ams),
        ("std::mark::ams::article", Self::AmsArticle),
        ("std::mark::ams::math", Self::AmsMath),
        ("std::mark::jlreq", Self::Jlreq),
        ("std::mark::js", Self::JapaneseArticle),
        ("std::mark::print", Self::Printing),
        ("std::mark::journal", Self::Journal),
        ("std::mark::notes", Self::ResearchNotes),
        ("std::mark::slides", Self::Slides),
        ("std::mark::score", Self::MarkScore),
        ("std::mark::harmony", Self::MarkHarmony),
        ("std::mark::compose", Self::MarkCompose),
        ("std::mark::music", Self::MarkMusic),
        ("std::mark::improv", Self::MarkImprov),
        ("std::mark::performance", Self::MarkPerformance),
        ("std::mark::score_view", Self::ScoreView),
        ("std::mark::timbre", Self::MarkTimbre),
        ("std::mark::timbre_view", Self::TimbreView),
        ("std::mark::movie", Self::Movie),
        ("std::mark::layout3", Self::Layout3),
        ("std::mark::layout3::frame", Self::Layout3Frame),
        ("std::mark::layout3::curve", Self::Layout3Curve),
        ("std::mark::layout3::views", Self::Layout3Views),
        ("std::mark::layout3::sweep", Self::Layout3Sweep),
        ("std::mark::layout3::camera", Self::Layout3Camera),
        ("std::mark::layout3::mesh", Self::Layout3Mesh),
        ("std::window", Self::Window),
        ("std::physics", Self::Physics),
        ("std::game", Self::Game),
        ("std::game::timeline", Self::GameTimeline),
        ("std::game::sprites", Self::GameSprites),
        ("std::game::tiles", Self::GameTiles),
        ("std::mark::beamer", Self::Beamer),
        ("std::mark::page", Self::Page),
        ("std::mark::cd", Self::CommutativeDiagram),
        ("std::mark::sketch", Self::Sketch),
        ("std::mark::tabular", Self::Tabular),
        ("std::mark::lecture", Self::Lecture),
        ("std::mark::beamer::theme", Self::FrameTheme),
        ("std::mark::beamer::talk", Self::Talk),
        ("std::mark::beamer::flow", Self::FlowSlides),
        ("std::mark::latex", Self::Latex),
        ("std::mark::drawing", Self::Drawing),
        ("std::mark::inputs", Self::PaperInputs),
        ("std::mark::diagram", Self::Diagram),
        ("std::mark::plot", Self::Plot),
        ("std::mark::stats", Self::StatisticalFigures),
        ("std::mark::article", Self::Article),
        ("std::yumark::article", Self::Article),
        ("std::bioc", Self::Bioc),
        ("std::bioc::pcatools", Self::BiocPcaTools),
        ("std::bioc::delayed", Self::BiocDelayed),
        ("std::bioc::scaled", Self::BiocScaled),
        ("std::bioc::singular", Self::BiocSingular),
        ("std::bioc::views", Self::BiocViews),
        ("std::bioc::sparse", Self::BiocSparse),
        ("std::bioc::compact", Self::BiocCompact),
        ("std::bioc::products", Self::BiocProducts),
        ("std::bioc::randomized", Self::BiocRandomized),
        ("std::bioc::files", Self::BiocFiles),
        ("std::bioc::fastq", Self::BiocFastq),
        ("std::bioc::text_input", Self::BiocTextInput),
        ("std::bioc::pairs", Self::BiocPairs),
        ("std::bioc::masked_files", Self::BiocMaskedFiles),
        ("std::bioc::hdf5", Self::BiocHdf5),
        ("std::bioc::file_pca", Self::BiocFilePca),
        ("std::bioc::pcatools_file", Self::BiocPcatoolsFile),
        ("std::bioc::pcatools_hdf5", Self::BiocPcatoolsHdf5),
        ("std::bioc::exchange", Self::BiocExchange),
        ("std::bioc::matrix_market", Self::BiocMatrixMarket),
        ("std::bioc::matrix", Self::BiocMatrix),
        ("std::bioc::series", Self::BiocSeries),
        ("std::bioc::missing", Self::BiocMissing),
        ("std::bioc::neighbors", Self::BiocNeighbors),
        ("std::bioc::graphs", Self::BiocGraphs),
        ("std::bioc::communities", Self::BiocCommunities),
        ("std::bioc::bluster", Self::BiocBluster),
        ("std::bioc::stability", Self::BiocStability),
        ("std::bioc::ensemble", Self::BiocEnsemble),
        ("std::bioc::minibatch", Self::BiocMinibatch),
        ("std::bioc::affinity", Self::BiocAffinity),
        ("std::bioc::som", Self::BiocSom),
        ("std::bioc::dmm", Self::BiocDmm),
        ("std::bioc::walktrap", Self::BiocWalktrap),
        ("std::bioc::manifold", Self::BiocManifold),
        ("std::bioc::procrustes", Self::BiocProcrustes),
        ("std::bioc::isomap", Self::BiocIsomap),
        ("std::bioc::tsne", Self::BiocTsne),
        ("std::bioc::barnes_hut", Self::BiocBarnesHut),
        ("std::bioc::umap", Self::BiocUmap),
        ("std::bioc::multi_assay", Self::BiocMultiAssay),
        ("std::bioc::single_cell", Self::BiocSingleCell),
        ("std::mark::pcatools", Self::PcaFigures),
        ("std::mark::clusters", Self::ClusterFigures),
        ("std::mark::manifold", Self::ManifoldFigures),
        ("std::bioc::vectors", Self::BiocVectors),
        ("std::bioc::ranges", Self::BiocRanges),
        ("std::stats", Self::Stats),
        ("std::stats::adjust", Self::StatsAdjust),
        ("std::stats::anova", Self::StatsAnova),
        ("std::stats::arima", Self::StatsArima),
        ("std::stats::bayes", Self::StatsBayes),
        ("std::stats::bayes_lm", Self::StatsBayesLm),
        ("std::stats::calculus", Self::StatsCalculus),
        ("std::stats::categorical", Self::StatsCategorical),
        ("std::stats::causal", Self::StatsCausal),
        ("std::stats::classification", Self::StatsClassification),
        ("std::stats::cluster", Self::StatsCluster),
        ("std::stats::comparisons", Self::StatsComparisons),
        ("std::stats::concentrated", Self::StatsConcentrated),
        ("std::stats::count_fitting", Self::StatsCountFitting),
        ("std::stats::counts", Self::StatsCounts),
        ("std::stats::covariance", Self::StatsCovariance),
        ("std::stats::cox", Self::StatsCox),
        ("std::stats::dataframe", Self::StatsDataFrame),
        ("std::stats::design", Self::StatsDesign),
        ("std::stats::diagnostics", Self::StatsDiagnostics),
        ("std::stats::discriminant", Self::StatsDiscriminant),
        ("std::stats::dist", Self::StatsDist),
        ("std::stats::distance", Self::StatsDistance),
        ("std::stats::effects", Self::StatsEffects),
        ("std::stats::estimates", Self::StatsEstimates),
        ("std::stats::exact", Self::StatsExact),
        ("std::stats::features", Self::StatsFeatures),
        ("std::stats::fitting", Self::StatsFitting),
        ("std::stats::forecast", Self::StatsForecast),
        ("std::stats::frame", Self::StatsFrame),
        ("std::stats::frame_groups", Self::StatsFrameGroups),
        ("std::stats::frame_join", Self::StatsFrameJoin),
        ("std::stats::frame_model", Self::StatsFrameModel),
        ("std::stats::frame_reshape", Self::StatsFrameReshape),
        ("std::stats::frame_responses", Self::StatsFrameResponses),
        ("std::stats::gap", Self::StatsGap),
        ("std::stats::glm", Self::StatsGlm),
        ("std::stats::gof", Self::StatsGof),
        ("std::stats::gower", Self::StatsGower),
        ("std::stats::group", Self::StatsGroup),
        ("std::stats::infer", Self::StatsInfer),
        ("std::stats::integration", Self::StatsIntegration),
        ("std::stats::iv", Self::StatsIv),
        ("std::stats::kalman", Self::StatsKalman),
        ("std::stats::laws", Self::StatsLaws),
        ("std::stats::learners", Self::StatsLearners),
        ("std::stats::matrix", Self::StatsMatrix),
        ("std::stats::mcmc", Self::StatsMcmc),
        ("std::stats::medoids", Self::StatsMedoids),
        ("std::stats::methods", Self::StatsMethods),
        ("std::stats::metrics", Self::StatsMetrics),
        ("std::stats::missing", Self::StatsMissing),
        ("std::stats::mixed", Self::StatsMixed),
        ("std::stats::model", Self::StatsModel),
        ("std::stats::model_data", Self::StatsModelData),
        ("std::stats::model_tests", Self::StatsModelTests),
        ("std::stats::multivariate", Self::StatsMultivariate),
        ("std::stats::noncentral", Self::StatsNoncentral),
        ("std::stats::nonlinear", Self::StatsNonlinear),
        ("std::stats::normality", Self::StatsNormality),
        ("std::stats::numeric", Self::StatsNumeric),
        ("std::stats::optimize", Self::StatsOptimize),
        ("std::stats::order", Self::StatsOrder),
        ("std::stats::ordination", Self::StatsOrdination),
        ("std::stats::origin", Self::StatsOrigin),
        ("std::stats::panel", Self::StatsPanel),
        ("std::stats::partitions", Self::StatsPartitions),
        ("std::stats::plot_data", Self::StatsPlotData),
        ("std::stats::posthoc", Self::StatsPosthoc),
        ("std::stats::power", Self::StatsPower),
        ("std::stats::prediction", Self::StatsPrediction),
        (
            "std::stats::random_coefficients",
            Self::StatsRandomCoefficients,
        ),
        ("std::stats::regularized", Self::StatsRegularized),
        ("std::stats::report", Self::StatsReport),
        ("std::stats::resampling", Self::StatsResampling),
        ("std::stats::responses", Self::StatsResponses),
        ("std::stats::robust", Self::StatsRobust),
        ("std::stats::robust_regression", Self::StatsRobustRegression),
        ("std::stats::sample", Self::StatsSample),
        ("std::stats::series", Self::StatsSeries),
        ("std::stats::sliding", Self::StatsSliding),
        ("std::stats::smoothing", Self::StatsSmoothing),
        ("std::stats::special", Self::StatsSpecial),
        ("std::stats::spectral", Self::StatsSpectral),
        ("std::stats::splines", Self::StatsSplines),
        ("std::stats::stationarity", Self::StatsStationarity),
        ("std::stats::survival", Self::StatsSurvival),
        ("std::stats::table", Self::StatsTable),
        ("std::stats::validation", Self::StatsValidation),
        ("std::stats::vectors", Self::StatsVectors),
        ("std::stats::weights", Self::StatsWeights),
    ];
    pub fn resolve(path: &str) -> Option<Self> {
        Self::MODULES
            .iter()
            .find_map(|&(name, module)| (name == path).then_some(module))
    }
    // The caller identified the prebound root. The final tail
    // names the value and is not part of the program's lookup key.
    pub(super) fn qualified(head: &super::Node) -> Option<Self> {
        let mut tail = head
            .next_sibling()
            .filter(|n| n.kind() == super::K::PathTail)?;
        let mut path = String::from("std");
        while let Some(next) = tail
            .next_sibling()
            .filter(|n| n.kind() == super::K::PathTail)
        {
            path.push_str("::");
            path.push_str(&super::identifier(&tail).ok()?);
            tail = next;
        }
        Self::resolve(&path)
    }

    pub fn load(self, lib: &Prelude) -> Result<&Library, Diagnostic> {
        let cache = &lib.modules.scripts[self as usize];
        if let Some(program) = cache.get() {
            return Ok(program);
        }
        let surface = self.surface(lib)?;
        Ok(cache.get_or_init(|| Library {
            root: surface.root.green().into_owned(),
            programs: surface.sites.programs,
            control_names: surface.sites.control_names,
            needs_site_checks: surface.sites.needs_site_checks,
            pattern_type_starts: surface.sites.pattern_type_starts,
            parser_actions: surface.sites.parser_actions,
            args: surface.args,
            float_rows: surface.float_rows,
            hdf5: surface.hdf5,
            read_stream: surface.read_stream,
            math: surface.math || surface.math_type,
        }))
    }
}

// Declaration-only libraries enter the same role/instance pass as
// authored headers. No value initializers run when a glob is opened.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Headers {
    Format,
    Html,
    Paper,
    Math,
}

impl Headers {
    pub(super) const MODULES: &'static [(&'static str, Self)] = &[
        ("std::mark::format", Self::Format),
        ("std::yumark::format", Self::Format),
        ("std::mark::html", Self::Html),
        ("std::yumark::html", Self::Html),
        ("std::mark::paper", Self::Paper),
        ("std::yumark::paper", Self::Paper),
        ("std::mark::math", Self::Math),
        ("std::yumark::math", Self::Math),
    ];
    pub fn resolve(path: &str) -> Option<Self> {
        Self::MODULES
            .iter()
            .find_map(|&(name, module)| (name == path).then_some(module))
    }
    pub(super) fn module(self) -> Module {
        match self {
            Self::Format => Module::HeaderFormat,
            Self::Html => Module::HeaderHtml,
            Self::Paper => Module::HeaderPaper,
            Self::Math => Module::HeaderMath,
        }
    }
}

pub(super) const REFERENCE_KEY: &str = "std::prelude::ref";

// Keep the editor's namespace candidates and the compiler's direct
// string match on the same list of executable value modules.
macro_rules! value_modules {
    ($($path:literal => $module:ident),+ $(,)?) => {
        pub(super) const VALUE_PATHS: &'static [&'static str] = &[$($path),+];

        pub(super) fn values(path: &str) -> Option<(&'static str, Self)> {
            match path {
                $($path => Some(($path, Self::$module)),)+
                "std::io" => Some(("std::io::console", Self::Console)),
                _ => None,
            }
        }
    };
}

impl Module {
    value_modules! {
        "std::control::junction" => Junction,
        "std::control::nondet" => Nondet,
        "std::control::task" => Task,
        "std::io::file" => File,
        "std::io::net" => Net,
        "std::io::process" => Process,
        "std::io::http" => Http,
        "std::io::env" => Env,
        "std::window::host" => WindowHost,
        "std::time" => Time,
        "std::int" => Int,
        "std::float" => Floats,
        "std::data::range" => Range,
        "std::data::list" => List,
        "std::data::map" => OrderedMap,
        "std::data::json" => Json,
        "std::data::set" => OrderedSet,
        "std::data::opt" => Opt,
        "std::data::result" => Result,
        "std::text::str" => Strings,
        "std::text::bytes" => Bytes,
        "std::text::path" => Path,
        "std::text::config" => Config,
        "std::text::regex" => Regex,
        "std::text::parse" => Parse,
        "std::io::console" => Console,
    }
}

#[derive(Default)]
struct DirectExports {
    types: HashSet<String>,
    names: HashSet<String>,
}

impl Prelude {
    pub(super) fn implicit_values(&self) -> &OnceLock<HashMap<String, String>> {
        &self.modules.implicit_values
    }

    pub(super) fn interfaces(&self) -> &super::script::text::Interfaces {
        &self.modules.interfaces
    }

    pub(super) fn schemes(&self) -> &super::script::LibrarySchemes {
        &self.modules.schemes
    }

    // The qualified operation and all its prefix aliases have one
    // nominal identity, even when their spellings differ.
    pub(super) fn exit_operation(&self, owner: &str, name: &str) -> Option<&crate::effect::Mark> {
        let op = &self.exports.acts.get(owner)?.operations.get(name)?.mark;
        self.escapes
            .operations
            .values()
            .any(|key| key == op)
            .then_some(op)
    }

    pub fn standard() -> Result<&'static Self, Diagnostic> {
        static LIB: OnceLock<Prelude> = OnceLock::new();
        if let Some(module) = LIB.get() {
            return Ok(module);
        }
        let module = Self::load_standard()?;
        Ok(LIB.get_or_init(|| module))
    }

    pub(super) fn load_standard() -> Result<Self, Diagnostic> {
        #[cfg(not(target_family = "wasm"))]
        let trees = Some(packed::bootstrap());
        #[cfg(target_family = "wasm")]
        let trees = None;
        let mut module = Self::load_modules(PRELUDE.into(), trees)?;
        module.standard_entry = true;
        let lists = module.bundled(Module::List)?;
        let scope = Arc::get_mut(&mut module.exports).unwrap();
        for item in lists.children().filter(|n| n.kind() == K::EnumDeclaration) {
            scope.declare_view(&item)?;
        }
        Ok(module)
    }

    pub(super) fn reference_module(path: &str) -> bool {
        matches!(path, "std::prelude" | "std::control::var")
    }

    // §8.5. These qualified names export the very same declaration from
    // the installed prelude. A custom prelude does not export either alias.
    pub(super) fn reference_export(&self, path: &str, name: &str) -> bool {
        self.standard_entry
            && Self::reference_module(path)
            && name == "ref"
            && self.exports.structures.contains_key(name)
    }

    // §8.5. This compatibility module has a closed export surface;
    // other standard paths still use their existing resolvers.
    pub(super) fn control_var_export(&self, name: &str) -> Option<bool> {
        self.standard_entry
            .then(|| matches!(name, "var" | "ref") && self.exports.declared_type(name))
    }

    // Only these leaf files have no extra host or prelude exports.
    // Defer if the source contains any declaration we cannot classify.
    fn direct_exports(&self, path: &str) -> Option<Arc<DirectExports>> {
        if !self.standard_entry {
            return None;
        }
        let (key, module) = Module::values(path)?;
        if !matches!(
            module,
            Module::Time | Module::Bytes | Module::List | Module::Regex | Module::Path
        ) || key != path
        {
            return None;
        }
        self.source_exports(key, module)
    }

    // Index declarations, not method names or names inherited from another
    // module. Callers decide whether the source describes the entire namespace.
    fn source_exports(&self, key: &'static str, module: Module) -> Option<Arc<DirectExports>> {
        let cached = self.modules.direct_exports.lock().ok()?.get(key).cloned();
        if let Some(exports) = cached {
            return exports;
        }
        let exports = self.bundled(module).ok().and_then(|root| {
            let mut exports = DirectExports::default();
            for item in root.children() {
                if matches!(item.kind(), K::ModDeclaration | K::UseDeclaration) {
                    return None;
                }
                if item.kind() == K::BindingStatement {
                    if super::script::exports::public(&item) {
                        let pattern = super::one(&item.first_child()?, K::Pattern).ok()?;
                        exports.names.extend(super::binders::names(&pattern).ok()?);
                    }
                    continue;
                }
                if !tokens(&item).any(|t| t.kind() == K::PubKw) {
                    continue;
                }
                match item.kind() {
                    K::ActDeclaration
                    | K::EnumDeclaration
                    | K::ErrorDeclaration
                    | K::RoleDeclaration
                    | K::StructDeclaration
                    | K::TypeDeclaration => {
                        let name = super::identifier(&item).ok()?;
                        exports.names.insert(name.clone());
                        exports.types.insert(name);
                    }
                    _ => return None,
                }
            }
            Some(Arc::new(exports))
        });
        self.modules
            .direct_exports
            .lock()
            .ok()?
            .insert(key, exports.clone());
        exports
    }

    pub(super) fn direct_module_type_export(&self, path: &str, name: &str) -> Option<bool> {
        // §8.5: the text module's ref companion provides methods, not
        // a type declaration. Its other exports retain their own checks.
        if self.standard_entry && path == "std::text::str" && name == "ref" {
            return Some(false);
        }
        if self.standard_entry
            && let Some((key, module @ (Module::Int | Module::Result))) = Module::values(path)
            && key == path
        {
            // These leaf files define ordinary functions directly. Result
            // also shares constructors with the prelude. Do not infer absence
            // from this partial inventory, or use it for expression lookup.
            let exports = self.source_exports(key, module)?;
            return if exports.types.contains(name) {
                Some(true)
            } else if exports.names.contains(name) {
                Some(false)
            } else {
                None
            };
        }
        Some(self.direct_exports(path)?.types.contains(name))
    }

    pub(super) fn direct_module_export(&self, path: &str, name: &str) -> Option<bool> {
        Some(self.direct_exports(path)?.names.contains(name))
    }

    /// Whether a path of the bundled library starts at one of its
    /// modules. The rest can name a companion inside that module.
    pub(super) fn names_library_module(path: &str) -> bool {
        // These modules only supply declarations to the prelude or are
        // loaded for one purpose, so no table of values, programs or
        // headers lists them.
        const DECLARATIONS: [&str; 19] = [
            "std::prelude",
            "std::control::var",
            "std::control::flow",
            "std::core::cmp",
            "std::core::fmt",
            "std::data::fold",
            "std::list",
            "std::num",
            "std::testing",
            "std::math",
            "std::io::args",
            "std::io::float_rows",
            "std::io::hdf5",
            "std::io::read_stream",
            "std::yumark",
            "std::yumark::chapters",
            "std::yumark::layout",
            "std::yumark::references",
            "std::yumark::resource",
        ];
        let mut path = path;
        loop {
            if Module::VALUE_PATHS.contains(&path)
                || ScriptModule::resolve(path).is_some()
                || Headers::resolve(path).is_some()
                || DECLARATIONS.contains(&path)
            {
                return true;
            }
            let Some((outer, _)) = path.rsplit_once("::") else {
                return false;
            };
            path = outer;
        }
    }

    // §2.4. Opening the same exports twice keeps their original keys.
    // A supplied prelude need not have re-exported these modules.
    pub(super) fn already_open(&self, path: &str) -> bool {
        match path {
            "std" => true,
            "std::testing" => self.testing.is_some(),
            // §8.5. These exports have their definitions in the 0.2.0-preview prelude.
            "std::prelude"
            | "std::control::var"
            | "std::data::result::result"
            | "std::data::opt"
            | "std::data::opt::opt" => self.standard_entry,
            "std::control::junction" => self.standard_junction,
            "std::control::nondet" => self.standard_nondet,
            "std::control::flow" => self.standard_flow,
            "std::data::fold" => self.standard_fold,
            "std::list" => self.standard_index,
            "std::num" => self.standard_num,
            "std::core::cmp" => self.standard_cmp,
            "std::core::fmt" => self.standard_entry,
            _ => false,
        }
    }

    /// The supported module consists of public declarations and
    /// public companion globs. An empty prelude disables implicit names.
    pub fn load(text: Arc<str>) -> Result<Self, Diagnostic> {
        Self::load_modules(text, None)
    }

    fn load_modules(
        text: Arc<str>,
        trees: Option<(rowan::GreenNode, rowan::GreenNode)>,
    ) -> Result<Self, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let root = match &trees {
            Some((tree, _)) => super::surface::project_root(tree, &text)?.root,
            None => parse(text.clone(), header.clone(), Arc::default())?.root,
        };
        let mut exports = Scope::default();
        let mut standard_junction = false;
        let mut standard_nondet = false;
        let mut standard_fold = false;
        let mut standard_index = false;
        let mut standard_num = false;
        let mut standard_cmp = false;
        let mut standard_flow = false;
        let mut standard_testing = false;
        let mut bodies = operators::Bodies::default();
        let mut infix = HashMap::new();
        let mut prefixes = Vec::new();
        let mut projections = HashMap::new();
        let mut not = std::collections::HashSet::new();
        let mut items = root.children();
        while let Some(node) = items.next() {
            if !tokens(&node).any(|t| t.kind() == K::PubKw) {
                return Err(unsupported(&node));
            }
            if node.kind() == K::OperatorHeader {
                let rhs = items.next().ok_or_else(|| unsupported(&node))?;
                operators::load(
                    &mut infix,
                    &mut prefixes,
                    &mut not,
                    &mut projections,
                    &mut bodies,
                    &node,
                    &rhs,
                )?;
            } else if node.kind() == K::UseDeclaration {
                match super::declarations::glob(&node)?.as_str() {
                    "std::control::junction" => standard_junction = true,
                    "std::control::nondet" => standard_nondet = true,
                    "std::data::fold" => standard_fold = true,
                    "std::list" => standard_index = true,
                    "std::num" => standard_num = true,
                    "std::core::cmp" => standard_cmp = true,
                    "std::testing" => standard_testing = true,
                    "std::control::flow" => standard_flow = true,
                    _ => exports.declare(&node)?,
                }
            } else if node.kind() == K::EnumDeclaration {
                exports.declare_script_enum(&node)?;
            } else {
                exports.declare(&node)?;
            }
        }
        let mut testing = None;
        let mut companion = None;
        if standard_testing {
            let source: Arc<str> = TESTING.into();
            let testing_header = Arc::new(scan_header(source.clone()));
            let module = match trees {
                Some((_, tree)) => super::surface::project_root(&tree, TESTING)?.root,
                None => {
                    let imported = imports::environment(&text, &header, None)
                        .map_err(|_| unsupported(&root))?;
                    parse(source, testing_header.clone(), Arc::new(imported))?.root
                }
            };
            for op in module.children().filter(|n| n.kind() == K::OperatorHeader) {
                let rhs = op.next_sibling().ok_or_else(|| unsupported(&op))?;
                operators::load(
                    &mut infix,
                    &mut prefixes,
                    &mut not,
                    &mut projections,
                    &mut bodies,
                    &op,
                    &rhs,
                )?;
            }
            testing = Some(module.green().into_owned());
            companion = Some(testing_header);
        }
        let syntax =
            imports::environment(&text, &header, companion.as_deref().map(|h| (TESTING, h)))
                .map_err(|_| unsupported(&root))?;
        Ok(Self {
            render_site: None,
            standard_entry: false,
            escapes: Arc::new(Escapes::resolve(&exports, prefixes)?),
            exports: Arc::new(exports),
            standard_junction,
            standard_nondet,
            standard_fold,
            standard_index,
            standard_num,
            standard_cmp,
            standard_flow,
            testing,
            bodies: Arc::new(bodies),
            modules: Arc::default(),
            infix: Arc::new(infix),
            projections: Arc::new(projections),
            not: Arc::new(not),
            syntax: Arc::new(syntax),
        })
    }

    pub(super) fn parse(&self, text: Arc<str>) -> Result<super::Node, Diagnostic> {
        Ok(self.surface(text)?.root)
    }

    pub(super) fn surface(&self, text: Arc<str>) -> Result<super::surface::Surface, Diagnostic> {
        self.surface_at(text, None, None)
    }

    pub(super) fn num_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.num_contract.get().is_none() {
            let root = self.bundled(Module::Num)?;
            super::script::operator_contract(&root, false)?;
            self.modules.num_contract.get_or_init(|| ());
        }
        Ok(())
    }

    pub(super) fn cmp_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.cmp_contract.get().is_none() {
            let root = self.bundled(Module::Cmp)?;
            super::script::operator_contract(&root, true)?;
            self.modules.cmp_contract.get_or_init(|| ());
        }
        Ok(())
    }

    pub(super) fn fold_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.fold_contract.get().is_none() {
            let root = self.bundled(Module::Fold)?;
            let defaults = super::script::fold_contract(&root)?;
            self.modules.fold_contract.get_or_init(|| defaults);
        }
        Ok(())
    }

    pub(super) fn fold_defaults(&self) -> impl Iterator<Item = &str> {
        self.modules
            .fold_contract
            .get()
            .into_iter()
            .flat_map(|m| m.keys().map(String::as_str))
    }

    pub(super) fn fold_default(&self, name: &str) -> Option<&str> {
        self.modules
            .fold_contract
            .get()?
            .get(name)
            .map(String::as_str)
    }

    pub(super) fn bundled(&self, module: Module) -> Result<super::Node, Diagnostic> {
        let cache = &self.modules.trees[module as usize];
        if let Some(green) = cache.get() {
            return Ok(super::Node::new_root(green.clone()));
        }
        let root = module.surface(self)?.root;
        cache.get_or_init(|| root.green().into_owned());
        Ok(root)
    }

    pub(super) fn is_negation(&self, spelling: &str) -> bool {
        !self.escapes.operations.contains_key(spelling)
            && !self.not.contains(spelling)
            && !self.bodies.prefix(spelling)
            && !self.projections.contains_key(spelling)
            && self
                .syntax
                .operators()
                .definition(spelling)
                .is_some_and(|d| d.declaration_site(OperatorFixity::Prefix).is_some())
    }

    /// Resolve a callback field and substitute just the receiver parameters.
    pub fn field(&self, owner: &str, label: &str, args: &[Argument]) -> Result<Field, FieldError> {
        self.exports
            .structures
            .get(owner)
            .ok_or(FieldError::UnknownOwner)?
            .field(label, args)
    }

    pub fn compile(&self, text: Arc<str>) -> Result<Checked, Diagnostic> {
        entry(self.parse(text)?, Scope::child(self.exports.clone()))
    }
}

/// The host supplies one non-returning call of type str -> never.
/// Its message is part of the Yulang body, not chosen by the optimizer.
pub(super) fn abort_message(expr: &super::Node) -> Result<Arc<str>, Diagnostic> {
    let parts = super::message::parse::<()>(expr, Err).map_err(|n| unsupported(&n))?;
    match parts.as_slice() {
        [] => Ok(Arc::from("")),
        [super::message::Part::Text(text)] => Ok(text.clone()),
        _ => Err(unsupported(expr)),
    }
}

/// A prefix becomes an exit only when its declaration points to a
/// non-resuming operation and the exported handler returns that payload.
#[derive(Default)]
pub(super) struct Escapes {
    pub owners: HashMap<u64, String>,
    pub operations: HashMap<String, crate::effect::Mark>,
    pub handlers: super::modules::NameMap<crate::effect::Mark>,
}

impl Escapes {
    fn resolve(
        scope: &Scope,
        paths: Vec<(String, super::Node, super::Node)>,
    ) -> Result<Self, Diagnostic> {
        use super::{acts::Ty, identifier};
        use crate::effect::fold::{Arm, Source};
        let mut names = Self::default();
        for (op, owner, method) in paths {
            let owner_name = identifier(&owner)?;
            let family = scope
                .acts
                .get(&owner_name)
                .ok_or_else(|| unsupported(&owner))?;
            let action = family
                .operations
                .get(&identifier(&method)?)
                .ok_or_else(|| unsupported(&method))?;
            if action.input != Ty::Param || action.output != Ty::Never {
                return Err(unsupported(&method));
            }
            names.owners.insert(action.mark.parent, owner_name);
            names.operations.insert(op, action.mark.clone());
            for (name, handler) in &family.handlers {
                if !handler.has_state
                    && handler.arms.len() == 1
                    && handler.arms.get(&action.mark) == Some(&Arm::Finish(Source::Arg))
                {
                    let mark = names
                        .handlers
                        .entry(name.clone())
                        .or_insert_with(|| action.mark.clone());
                    if *mark != action.mark {
                        return Err(super::error(&owner, super::Cause::Ambiguous(name.clone())));
                    }
                }
            }
        }
        Ok(names)
    }

    pub fn unhandled(&self, mark: &crate::effect::Mark, site: &super::Node) -> Diagnostic {
        let name = self.operations.iter().find(|(_, m)| *m == mark);
        Diagnostic {
            operation: name.map(|(name, _)| name.as_str().into()),
            ..super::error(site, super::Cause::Unhandled(mark.clone()))
        }
    }
}

#[cfg(test)]
mod library_paths {
    use super::Prelude;
    use std::path::Path;

    fn visit(folder: &Path, path: &str, seen: &mut usize) {
        for entry in std::fs::read_dir(folder).unwrap() {
            let entry = entry.unwrap().path();
            let name = entry.file_stem().unwrap().to_str().unwrap();
            let path = format!("{path}::{name}");
            if entry.is_dir() {
                visit(&entry, &path, seen);
            } else if entry.extension().is_some_and(|e| e == "yu") {
                assert!(Prelude::names_library_module(&path), "{path}");
                *seen += 1;
            }
        }
    }

    #[test]
    fn partial_type_exports_do_not_close_the_module() {
        let lib = Prelude::standard().unwrap();
        for (path, value) in [
            ("std::int", "div"),
            ("std::int", "eq"),
            ("std::data::result", "map"),
            ("std::data::result", "and_then"),
        ] {
            assert_eq!(lib.direct_module_type_export(path, value), Some(false));
            assert_eq!(lib.direct_module_export(path, value), None);
            assert_eq!(lib.direct_module_type_export(path, "unlisted"), None);
        }
        assert_eq!(
            lib.direct_module_type_export("std::data::result", "result"),
            Some(true)
        );
        assert_eq!(
            lib.direct_module_type_export("std::data::result", "ok"),
            None
        );
        let custom = Prelude::load("".into()).unwrap();
        assert_eq!(custom.direct_module_type_export("std::int", "div"), None);
    }

    // The lists of the compiler must follow the files of the library.
    #[test]
    fn every_library_file_names_a_module() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/std");
        let mut seen = 0;
        visit(&root, "std", &mut seen);
        assert!(seen > 20);
        for path in [
            "std",
            "std::nowhere",
            "std::data",
            "std::data::nowhere",
            "std::io::nowhere",
        ] {
            assert!(!Prelude::names_library_module(path), "{path}");
        }
    }
}
