//! Read one bibliography as editor data, without evaluating a manuscript,
//! expanding macros or resolving crossrefs. Its keys occupy their own index.
use super::*;

pub struct Mark {
    pub span: Range<usize>,
    pub kind: &'static str,
    pub key: Option<String>,
}

impl Mark {
    fn token(span: Range<usize>, kind: &'static str) -> Self {
        Self {
            span,
            kind,
            key: None,
        }
    }

    fn key(span: Range<usize>, key: &str) -> Self {
        Self {
            span,
            kind: "label",
            key: Some(key.to_owned()),
        }
    }
}

fn bib(source: &str) -> Result<Vec<Mark>, Problem> {
    let raw = biblatex::RawBibliography::parse(source).map_err(|e| Problem {
        message: e.to_string(),
        range: e.span,
    })?;
    let mut marks = Vec::new();
    for abbreviation in raw.abbreviations {
        marks.push(Mark::token(abbreviation.key.span, "property"));
    }
    for item in raw.entries {
        let entry = item.v;
        marks.push(Mark::token(entry.kind.span, "keyword"));
        if !entry.kind.v.eq_ignore_ascii_case("xdata") {
            marks.push(Mark::key(entry.key.span, entry.key.v));
        }
        for field in entry.fields {
            marks.push(Mark::token(field.key.span, "property"));
        }
    }
    Ok(marks)
}

fn toml(source: &str) -> Result<Vec<Mark>, Problem> {
    let root = toml::de::DeTable::parse(source).map_err(|e| Problem {
        range: e.span().unwrap_or_default(),
        message: e.message().to_owned(),
    })?;
    let mut marks = Vec::new();
    for (id, value) in root.into_inner() {
        let Some(table) = value.get_ref().as_table() else {
            continue;
        };
        marks.push(Mark::key(id.span(), id.get_ref().as_ref()));
        for (key, _) in table {
            marks.push(Mark::token(key.span(), "property"));
        }
    }
    Ok(marks)
}

// The browser needs only the borrowed input and ordered marks. Avoid
// building an analysis with a second copy of the whole attachment there.
pub fn scan(path: &Path, text: &str) -> Option<Result<Vec<Mark>, Problem>> {
    let parsed = match path.extension()?.to_str()?.to_ascii_lowercase().as_str() {
        "bib" => bib(text),
        "toml" => toml(text),
        _ => return None,
    };
    Some(parsed.map(|mut marks| {
        // Table iteration and separate abbreviation lists need not
        // be source-ordered. Consumers convert ordered byte ranges.
        marks.sort_unstable_by_key(|m| m.span.start);
        marks
    }))
}

impl Analysis {
    /// Internal bridge for the preview and the language server. The editor
    /// opts in by opening a bibliography document. Never scan a directory.
    #[doc(hidden)]
    pub fn attachment(path: &Path, text: Arc<str>) -> Option<Self> {
        let scan = scan(path, &text)?;
        let mut index = Self::default();
        let mut file = File {
            path: path.to_owned(),
            selections: HashMap::new(),
            text,
            tokens: Vec::new(),
            headings: Vec::new(),
            problems: Vec::new(),
            warnings: Vec::new(),
            citations: Vec::new(),
        };
        match scan {
            Ok(marks) => {
                file.tokens.reserve(marks.len());
                let mut end = 0;
                for Mark { span, kind, key } in marks {
                    if span.start < end || file.text.get(span.clone()).is_none() {
                        continue;
                    }
                    end = span.end;
                    let symbol = key.map(|name| {
                        let id = index.symbols.len();
                        index.symbols.push(Symbol {
                            file: 0,
                            name,
                            range: span.clone(),
                            kind,
                            scope: 0..file.text.len(),
                            ty: None,
                            local: false,
                        });
                        id
                    });
                    file.tokens.push(Token {
                        range: span,
                        kind,
                        declaration: symbol.is_some(),
                        symbol,
                        sigil: false,
                    });
                }
            }
            Err(mut problem) => {
                if file.text.get(problem.range.clone()).is_none() {
                    problem.range = 0..0;
                }
                file.problems.push(problem);
            }
        }
        index.files.push(file);
        Some(index)
    }
}
