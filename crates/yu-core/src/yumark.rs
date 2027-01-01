//! Native, in-memory Yumark editor. The caller owns the text, revision
//! numbers, font bytes, UI and storage. Paths identify buffers, never files
//! to open. Construct and drive a session on one worker with a large stack
//! (the desktop bridge uses 32 MiB).
#[path = "../examples/math_pdf/renderer.rs"]
mod renderer;
mod tex_draft;
pub mod tex_map;
use crate::effect::nominal::syntax::script::ManuscriptSession;
pub use renderer::{
    Entry, Frame, Item, PanelSource, PlacedArea, Problem, Reveal, SlideInfo, TextArea, Vector,
};
use renderer::{Preview, Proof};
#[cfg(not(target_family = "wasm"))]
pub use renderer::{figure_size, preview_figure};
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
    path::{Path, PathBuf},
    sync::Arc,
};

pub struct Fonts {
    pub math: Vec<u8>,
    pub regular: Vec<u8>,
    pub bold: Vec<u8>,
}

/// A page of draw commands with source locations in UTF-8 byte offsets.
/// The slice may contain overlapping sites from nested commands.
pub struct Page<'a> {
    pub items: &'a [Item],
    pub entries: &'a [Entry],
}

pub struct Session {
    entry: PathBuf,
    preview: Preview,
    editor: Option<Preview>,
    files: HashMap<PathBuf, Arc<str>>,
    current: Option<Revision>,
    previous: Option<(u64, Proof)>,
    latest: Option<u64>,
}

struct Revision {
    id: u64,
    display: Proof,
    // Only needed when the display contains a temporary spelling.
    original: Option<Proof>,
    reveal: Option<Reveal>,
}

impl Session {
    /// An empty symbol string selects the renderer's full math repertoire.
    pub fn new(entry: &str, fonts: Fonts, symbols: &str) -> Result<Self, Problem> {
        let compiler = ManuscriptSession::new(Path::new(entry), "paper", "site");
        let preview = Preview::open(
            entry,
            compiler,
            symbols,
            fonts.math,
            fonts.regular,
            fonts.bold,
        )?;
        Ok(Self {
            entry: entry.into(),
            preview,
            editor: None,
            files: HashMap::new(),
            current: None,
            previous: None,
            latest: None,
        })
    }

    /// Keep the three mandatory buffers of `new` and supply the optional
    /// Roman family in body order (10pt, bold, 8pt, caps, 7pt). An invalid
    /// or incomplete family never partially replaces the base fonts.
    pub fn new_with_roman(
        entry: &str,
        fonts: Fonts,
        symbols: &str,
        roman: [Vec<u8>; 5],
    ) -> Result<Self, Problem> {
        let mut session = Self::new(entry, fonts, symbols)?;
        let [regular, bold, footnote, caps, script] = roman;
        session
            .preview
            .add_roman(regular, bold, footnote, caps, script);
        Ok(session)
    }

    /// Open the native editor's font bundle. Only the explicit directory
    /// and the normal optional font locations are read, never the entry.
    pub fn from_font_directory(
        entry: &str,
        directory: &Path,
        symbols: &str,
    ) -> Result<Self, Problem> {
        use renderer::fonts::{BODY, MATH, roman};
        let read = |name| std::fs::read(directory.join(name)).map_err(|e| format!("{name}: {e}"));
        let fonts = Fonts {
            math: read(MATH)?,
            regular: read(BODY[0])?,
            bold: read(BODY[1])?,
        };
        let mut session = if let Some(extra) = roman(Some(directory)) {
            Self::new_with_roman(entry, fonts, symbols, extra)
        } else {
            Self::new(entry, fonts, symbols)
        }?;
        if let Some(family) = renderer::fonts::japanese(Some(directory)) {
            session.preview.add_japanese(family);
        }
        if let Some(bytes) = renderer::fonts::script(Some(directory)) {
            session.preview.add_script(bytes);
        }
        Ok(session)
    }

    pub fn entry(&self) -> &Path {
        &self.entry
    }

    /// Supply only changed files, with None for a deletion. The first build
    /// includes the entry. A failed revision becomes the next input base but
    /// leaves the last successful display readable and disables both exports.
    /// Each request, including a change to the reveal range, needs a fresh id.
    pub fn build(
        &mut self,
        revision: u64,
        changes: impl IntoIterator<Item = (PathBuf, Option<Arc<str>>)>,
        english: bool,
        reveal: Option<&Reveal>,
    ) -> Result<&Frame, Problem> {
        if self.latest.is_some_and(|id| revision <= id) {
            return Err(outdated());
        }
        self.latest = Some(revision);
        for (path, text) in changes {
            if let Some(source) = text {
                self.files.insert(path, source);
            } else {
                self.files.remove(&path);
            }
        }
        let proof = self.preview.compose(&self.files, english)?;
        let spelling = reveal.and_then(|target| {
            let editor = self
                .editor
                .get_or_insert_with(|| self.preview.editing_session());
            target.compose(&proof, editor, &self.files, english)
        });
        let (display, original) = match spelling {
            Some(view) => (view, Some(proof)),
            None => (proof, None),
        };
        self.previous = self.current.take().map(|old| (old.id, old.display));
        let current = self.current.insert(Revision {
            id: revision,
            display,
            reveal: original.as_ref().and(reveal).cloned(),
            original,
        });
        Ok(&current.display.frame)
    }

    fn display(&self, revision: u64) -> Result<&Proof, Problem> {
        self.current
            .as_ref()
            .filter(|v| v.id == revision)
            .map(|v| &v.display)
            .ok_or_else(outdated)
    }

    fn exportable(&self, revision: u64) -> Result<&Revision, Problem> {
        self.current
            .as_ref()
            .filter(|v| v.id == revision && self.latest == Some(revision))
            .ok_or_else(outdated)
    }

    pub fn page(&self, revision: u64, page: usize) -> Result<Page<'_>, Problem> {
        page_of(self.display(revision)?, page)
    }

    /// The closest display site for a UTF-8 byte offset in one buffer.
    pub fn locate(
        &self,
        revision: u64,
        file: &Path,
        offset: usize,
    ) -> Result<Option<&Entry>, Problem> {
        Ok(self.display(revision)?.locate(file, offset))
    }

    /// Font metrics followed by an SVG path in font units, for a Glyph item.
    pub fn glyph(&self, key: u32) -> Result<String, Problem> {
        Ok(self.preview.glyph(key)?)
    }

    /// Export the canonical pages, even when a command is open on the paper.
    pub fn pdf(&self, revision: u64) -> Result<Vec<u8>, Problem> {
        let r = self.exportable(revision)?;
        Ok(r.original.as_ref().unwrap_or(&r.display).pdf()?)
    }

    /// Distinct image names from every slide of the canonical revision.
    /// These are buffer keys. The editor never opens the paths itself.
    pub fn pdf_image_names(&self, revision: u64) -> Result<Vec<&str>, Problem> {
        let r = self.exportable(revision)?;
        let proof = r.original.as_ref().unwrap_or(&r.display);
        let mut names: Vec<_> = proof
            .edition
            .scene
            .images()
            .map(|i| i.name.as_str())
            .collect();
        names.sort_unstable();
        names.dedup();
        Ok(names)
    }

    /// Supply exactly the PNG/JPEG buffers requested by this revision.
    /// A failed export never seeds the next request with stale image data.
    pub fn pdf_with_images(
        &self,
        revision: u64,
        images: HashMap<String, Vec<u8>>,
    ) -> Result<Vec<u8>, Problem> {
        let r = self.exportable(revision)?;
        Ok(r.original
            .as_ref()
            .unwrap_or(&r.display)
            .edition
            .pdf_with_images(images)?)
    }

    /// Run the accepted revision's program with a fresh TeX print job.
    /// This never runs a TeX engine or writes to a destination.
    pub fn latex(&self, revision: u64) -> Result<String, Problem> {
        self.latex_with_labels(revision, &[])
    }

    /// Keep the TeX keys of known targets without changing the compiled
    /// document, preview, or any later export from the session.
    pub fn latex_with_labels(
        &self,
        revision: u64,
        labels: &[(String, String)],
    ) -> Result<String, Problem> {
        self.latex_with_aliases(revision, labels, &[])
    }

    /// Preserve secondary TeX keys for the same live destinations.
    pub fn latex_with_aliases(
        &self,
        revision: u64,
        labels: &[(String, String)],
        aliases: &[(String, String)],
    ) -> Result<String, Problem> {
        let r = self.exportable(revision)?;
        let proof = r.original.as_ref().unwrap_or(&r.display);
        // Only a successful build of the latest inputs may use this image.
        // Reveal and placement trials do not compile in the canonical preview.
        self.preview
            .checked_latex(&self.entry, &self.files, proof, labels, aliases)
    }

    /// Reflow the raw spelling of the open command in the entry buffer.
    /// Does not parse or execute the edit, advance the revision, or change
    /// either export. Only previously captured layout computations can run.
    pub fn draft(&mut self, revision: u64, text: &str) -> Result<Draft, Problem> {
        let target = self
            .exportable(revision)?
            .reveal
            .as_ref()
            .filter(|r| r.file == self.entry)
            .ok_or_else(|| Problem::Message("no open command in entry".into()))?
            .clone();
        let source = self.files.get(&self.entry).ok_or_else(outdated)?;
        let editor = self.editor.as_mut().ok_or_else(outdated)?;
        let (proof, deferred) = editor.draft(&target, source, text)?;
        Ok(Draft { proof, deferred })
    }

    /// Preview moving a single uniquely named placement in the entry.
    /// Coordinates are absolute points. Hit ranges still refer to the
    /// original source until the editor commits both changes in one build.
    pub fn place(&mut self, revision: u64, panel: usize, x: u32, y: u32) -> Result<Draft, Problem> {
        let current = self.exportable(revision)?;
        let frame = &current.display.frame;
        let item = frame
            .area
            .panels
            .get(panel)
            .ok_or_else(|| Problem::Message("unknown slide panel".into()))?;
        if current.reveal.is_some()
            || !item
                .source
                .as_ref()
                .is_some_and(|site| site.x.is_some() && site.y.is_some())
        {
            return Err(Problem::Message(
                "slide coordinates are not directly editable".into(),
            ));
        }
        if u64::from(x) + u64::from(item.width) > frame.width as u64
            || u64::from(y) + u64::from(item.height) > frame.height as u64
        {
            return Err(Problem::Message("placed rectangle outside the page".into()));
        }
        let id = item.id;
        let (proof, deferred) = self.preview.place(id, x, y)?;
        Ok(Draft { proof, deferred })
    }

    /// Bidirectional references independent of any editor or visit history.
    /// Look up a window of targets, including origins outside that window.
    pub fn navigation(
        &self,
        revision: u64,
        pages: Range<usize>,
    ) -> Result<serde_json::Value, Problem> {
        let proof = self.display(revision)?;
        if pages.start > pages.end || pages.end > proof.count() {
            return Err(invalid_range());
        }
        Ok(proof.navigation(pages.start, pages.end))
    }

    /// JSON transport for existing canvas clients. Native embedders can use
    /// page() directly. Each connection owns its own outline cache.
    pub fn canvas(
        &self,
        revision: u64,
        pages: Range<usize>,
        base: Option<u64>,
        known: &mut HashSet<u32>,
    ) -> Result<serde_json::Value, Problem> {
        let proof = self.display(revision)?;
        let (first, end) = (pages.start, pages.end);
        if first > end || end > proof.count() {
            return Err(invalid_range());
        }
        let old = self
            .previous
            .as_ref()
            .filter(|(n, p)| Some(*n) == base && end <= p.count())
            .map(|(_, p)| p);
        let view = if let Some(previous) = old {
            proof.patch(previous, first, end)?
        } else {
            proof.view(first, end)?
        };
        let mut paths = Vec::new();
        for key in proof.glyphs(first, end) {
            if known.insert(key) {
                paths.push((key, self.glyph(key)?));
            }
        }
        let selection = proof.selection(old, first, end);
        Ok(serde_json::json!({
            "view": view, "links": proof.links(first, end), "selection": selection,
            "navigation": proof.navigation(first,end),
            "paths": paths, "patch": old.is_some(),
        }))
    }
}

/// Non-exportable preview. Spelling edits use the replacement text for
/// source mapping. Placement edits keep the accepted manuscript offsets.
pub struct Draft {
    proof: Proof,
    /// Actual calls to the captured defer evaluator across all layout passes.
    pub deferred: usize,
}

impl Draft {
    pub fn frame(&self) -> &Frame {
        &self.proof.frame
    }

    /// One self-contained canvas view, with the same coordinates and
    /// serialization as the ordinary display.
    pub fn view(&self, page: usize) -> Result<String, Problem> {
        let end = page.checked_add(1).ok_or_else(invalid_range)?;
        Ok(self.proof.view(page, end)?)
    }

    pub fn page(&self, page: usize) -> Result<Page<'_>, Problem> {
        page_of(&self.proof, page)
    }
}

fn page_of(proof: &Proof, page: usize) -> Result<Page<'_>, Problem> {
    let items = proof.pages.get(page).ok_or_else(invalid_range)?;
    let entries = &proof.entries[proof.starts[page]..proof.starts[page + 1]];
    Ok(Page { items, entries })
}

/// One-shot export for a host that only needs LaTeX. No fonts required.
pub fn latex(entry: &Path, files: &HashMap<PathBuf, Arc<str>>) -> Result<String, Problem> {
    renderer::export_latex(entry, files)
}

fn outdated() -> Problem {
    Problem::Message("outdated preview".into())
}

fn invalid_range() -> Problem {
    Problem::Message("invalid page range".into())
}

impl std::fmt::Display for Problem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Message(message) => f.write_str(message),
            Self::Located(message, path, _, _, line) => {
                write!(f, "{}:{line}: {message}", path.display())
            }
        }
    }
}
impl std::error::Error for Problem {}
