//! The file runner uses the same layout and painting code as math_pdf.
use krilla::{Data, text::Font};
use std::{
    collections::BTreeSet,
    fs,
    io::{self, Write},
    path::Path,
};
use yu_core::effect::nominal::syntax::{SourceFile, script::DeferredBoxes};

mod bibliography;
mod flow;
mod fonts;
mod measure;
#[allow(dead_code)]
mod origins;
mod painter;
mod panels;
#[allow(dead_code)]
mod scene;
mod texts;
#[allow(dead_code)]
mod timing;

pub(super) struct Renderer {
    pub options: Vec<String>,
    font: Font,
    table: measure::Table,
    bodies: Vec<Vec<u8>>,
    texts: texts::Texts,
}

impl Renderer {
    pub fn load(strings: BTreeSet<String>) -> Result<Self, String> {
        let read = |name| {
            let path = fonts::locate(name)?;
            fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
        };
        let data: Data = read(fonts::MATH)?.into();
        let table = measure::table(data.as_ref(), fonts::SYMBOLS, true)?;
        let font = Font::new(data, 0).ok_or("invalid math font")?;
        let bodies = fonts::BODY
            .into_iter()
            .map(read)
            .collect::<Result<Vec<_>, _>>()?;
        let mut options = vec!["--flow".into(), fonts::SYMBOLS.into()];
        options.extend(table.values().map(|n| n.to_string()));
        let texts = texts::Texts::prepare(bodies.iter().map(Vec::as_slice), &mut options, strings);
        Ok(Self {
            options,
            font,
            table,
            bodies,
            texts,
        })
    }

    pub fn render(
        self,
        source: &Path,
        text: &str,
        files: &[SourceFile],
        boxes: DeferredBoxes<'_>,
        documents: Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut layout = flow::Layout {
            boxes,
            lines: None,
            commands: String::new(),
            files: files.to_vec(),
            texts: self.texts,
        };
        let mut bodies = self.bodies;
        let mut documents = documents.into_iter().peekable();
        while let Some((path, commands)) = documents.next() {
            let target = Path::new(&path);
            if let Ok(existing) = target.canonicalize()
                && std::iter::once(source)
                    .chain(files.iter().map(|f| &**f))
                    .any(|input| input.canonicalize().is_ok_and(|p| p == existing))
            {
                return Err(format!("refusing to overwrite source file {path}"));
            }
            layout.commands = flow::resolve(commands, source, text, files)?;
            let data = if documents.peek().is_some() {
                bodies.clone()
            } else {
                std::mem::take(&mut bodies)
            };
            let (_, pdf) = flow::flow_pdf(
                &mut layout,
                std::slice::from_ref(&self.font),
                std::slice::from_ref(&self.table),
                data,
                text,
                None,
                &mut timing::Timing::default(),
            )?;
            save(target, &pdf).map_err(|e| format!("{path}: {e}"))?;
        }
        Ok(())
    }
}

// A failed write must not truncate a prior proof or a hard-linked input.
fn save(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let parent = path
        .parent()
        .ok_or_else(|| io::Error::other("invalid PDF destination"))?;
    let temporary = parent.join(format!(".yulang-{}.tmp", std::process::id()));
    let mut file = fs::File::create_new(&temporary)?;
    let written = file.write_all(bytes);
    drop(file);
    let result = written.and_then(|()| fs::rename(&temporary, path));
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    result
}
