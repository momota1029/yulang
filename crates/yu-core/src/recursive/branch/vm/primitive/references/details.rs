//! Alternate source fields. Keep name order, punctuation, choice of
//! preferred title and citation order in the document library.
use super::{line, parts};
use biblatex::{Chunk, ChunksRef, Person};

pub(super) const EXTRA: [&str; 11] = [
    "sentence-title",
    "series",
    "school",
    "address",
    "institution",
    "type",
    "organization",
    "howpublished",
    "month",
    "chapter",
    "mrnumber",
];

fn initials(person: &Person) -> String {
    if let Some(given) = &person.given_initials {
        return given
            .replace('.', " ")
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
    }
    person
        .given_name
        .split(|c: char| c.is_whitespace() || c == '~')
        .filter(|s| !s.is_empty())
        .map(|word| {
            word.split('-')
                .filter_map(|part| part.chars().find(|c| c.is_alphanumeric()))
                .map(|c| c.to_string())
                .collect::<Vec<_>>()
                .join("-")
        })
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn append(fields: &mut Vec<String>, names: &[Person]) {
    let column = |value: fn(&Person) -> String| {
        names
            .iter()
            .map(|person| line(&value(person)))
            .collect::<Vec<_>>()
            .join("\n")
    };
    fields.push(column(|p| {
        format!("{} {}", p.prefix, p.name).trim().to_owned()
    }));
    fields.push(column(|p| p.given_name.clone()));
    fields.push(column(|p| p.suffix.clone()));
    fields.push(column(initials));
}

// A protected group or a formula consumes the initial position without
// changing its own case. Preserve commands and addresses verbatim.
pub(super) fn sentence(source: &str, chunks: ChunksRef<'_>) -> String {
    let mut chunks = chunks.to_vec();
    let mut first = true;
    let mut colon = false;
    for chunk in &mut chunks {
        if let Chunk::Normal(s) = &mut chunk.v
            && !s.contains('\\')
        {
            *s = s
                .chars()
                .map(|ch| {
                    if ch.is_whitespace() {
                        first |= colon;
                        ch
                    } else {
                        let value = if first { ch } else { ch.to_ascii_lowercase() };
                        first = false;
                        colon = ch == ':';
                        value
                    }
                })
                .collect();
        } else {
            first = false;
            colon = false;
        }
    }
    parts::field(source, &chunks)
}

#[test]
fn fields_preserve_sortable_names_and_protected_spelling() {
    let rows = super::rows(
        "db.bib",
        r#"@article{a,
        author = {van Dyke, Jean-Paul R. and {Research Group}},
        title = {On {T}ests and $X$: New {API} Cases}}"#,
    )
    .unwrap();
    let cells: Vec<_> = rows[0].split('\t').collect();
    assert_eq!(cells[15], "van Dyke\nResearch Group");
    assert_eq!(cells[18], "J-P R\n");
    assert_eq!(cells[19], "On Tests and $X$: New API cases");
}
