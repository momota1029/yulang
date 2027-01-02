use super::Prelude;
use serde::Serialize;
use std::{collections::BTreeMap, fmt::Write, path::Path, sync::Arc};
use yu_syntax::{SyntaxKind as K, SyntaxNode, documentation::Declaration};

#[derive(Serialize)]
pub(super) struct Entry {
    pub file: String,
    pub line: usize,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub module: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    pub name: String,
    pub header: String,
    pub doc: String,
    #[serde(rename = "type", skip_serializing_if = "Option::is_none")]
    pub ty: Option<String>,
    #[serde(skip)]
    pub documents: Vec<SyntaxNode>,
}

impl Entry {
    pub fn title(&self, standard: bool) -> String {
        if standard {
            format!(
                "std::{}::{}",
                self.file.trim_end_matches(".yu").replace('/', "::"),
                self.key()
            )
        } else {
            self.key()
        }
    }
    fn key(&self) -> String {
        match &self.owner {
            Some(owner) => format!("{}{owner}.{}", self.module, self.name),
            None => format!("{}{}", self.module, self.name),
        }
    }
    fn new(file: &str, declaration: Declaration) -> Self {
        Self {
            file: file.into(),
            line: declaration.line,
            doc: declaration.text(),
            module: declaration.module,
            owner: declaration.owner,
            name: declaration.name,
            header: declaration.header,
            documents: declaration.documents,
            ty: None,
        }
    }
}

fn value(d: &Declaration) -> bool {
    d.item.kind() == K::BindingStatement
        && d.item
            .first_child()
            .is_some_and(|h| h.kind() == K::BindingHeader)
}

pub(super) fn source(
    lib: &Prelude,
    path: &Path,
    text: Arc<str>,
    private: bool,
) -> Result<Vec<Entry>, String> {
    let file = path.to_string_lossy();
    let checked = lib
        .check_documentation(path, text.clone(), private)
        .map_err(|e| {
            format!(
                "{}:{:?}: {}\n{}",
                e.source.as_deref().unwrap_or(path).display(),
                e.range,
                e.summary(),
                e.excerpt(&text).unwrap_or_default()
            )
        })?;
    for warning in checked.warnings {
        eprintln!("warning: {file}:{:?}: {}", warning.range, warning.message);
    }
    let mut types: BTreeMap<_, _> = checked.types.into_iter().collect();
    let mut entries = Vec::new();
    for source in checked.files {
        let file = source.path().to_string_lossy();
        for d in source.declarations()? {
            let published = value(&d)
                && d.item
                    .first_token()
                    .is_some_and(|t| matches!(t.kind(), K::PubKw | K::OurKw));
            let mut entry = Entry::new(&file, d);
            if published {
                entry.ty = types.remove(&entry.key()).flatten();
            }
            entries.push(entry);
        }
    }
    Ok(entries)
}

// A library source need not be a freestanding entry. Check public references
// in their actual importing environment, sharing one check per namespace.
// The synthetic aliases identify individual declarations, never members
// with a matching bare name. Only bundled identifiers enter this source.
pub(super) fn standard(lib: &Prelude, private: bool) -> Result<Vec<Entry>, String> {
    let mut entries = Vec::new();
    #[derive(Default)]
    struct Batch {
        aliases: String,
        methods: Vec<(usize, u32)>,
    }
    let mut batches = BTreeMap::<_, Batch>::new();
    for (file, declarations) in Prelude::standard_declarations(private)? {
        let module = file.trim_end_matches(".yu").replace('/', "::");
        let group = file.split('/').next().unwrap();
        for d in declarations {
            let published = value(&d) && d.item.first_token().is_some_and(|t| t.kind() == K::PubKw);
            let start = d.item.text_range().start();
            let mut entry = Entry::new(file, d);
            if published && let Some(owner) = &entry.owner {
                if entry.module.is_empty() {
                    entry.ty = lib
                        .standard_method_type(&format!("std::{module}"), owner, &entry.name)
                        .map_err(|e| format!("{file}:{}: {}", entry.line, e.summary()))?;
                }
                if entry.ty.is_none() {
                    batches
                        .entry(group)
                        .or_default()
                        .methods
                        .push((entries.len(), start.into()));
                }
            } else if published {
                writeln!(
                    batches.entry(group).or_default().aliases,
                    "pub api{} = std::{module}::{}{}",
                    entries.len(),
                    entry.module,
                    entry.name
                )
                .unwrap();
            }
            entries.push(entry);
        }
    }
    for (group, batch) in batches {
        if batch.aliases.is_empty() {
            continue;
        }
        let report = lib
            .check_standard_documentation(batch.aliases.as_str().into())
            .map_err(|e| {
                format!(
                    "standard library {group}: {}\n{}",
                    e.summary(),
                    e.excerpt(&batch.aliases).unwrap_or_default()
                )
            })?;
        for (index, offset) in batch.methods {
            let entry = &mut entries[index];
            entry.ty = report
                .method(&entry.file, offset, &entry.name)
                .map(str::to_owned);
        }
        for (name, ty) in report.types {
            let entry = name
                .strip_prefix("api")
                .and_then(|n| n.parse::<usize>().ok())
                .and_then(|i| entries.get_mut(i))
                .ok_or_else(|| format!("unexpected standard library export: {name}"))?;
            entry.ty = ty;
        }
    }
    Ok(entries)
}
