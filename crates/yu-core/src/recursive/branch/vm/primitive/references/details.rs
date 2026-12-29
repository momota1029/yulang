//! Alternate source fields. Keep name order, punctuation, choice of
//! preferred title and citation order in the document library.
use super::{line, parts};
use biblatex::{Chunk, ChunksRef, Person};

pub(super) const EXTRA: [&str; 13] = [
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
    "eid",
    "mid-note",
];

// Some styles join a note to the preceding sentence. Do not lower a
// protected name or a formula, or alter the original "note" field.
pub(super) fn mid_note(source: &str, chunks: ChunksRef<'_>) -> String {
    let note = parts::field(source, chunks);
    let first = chunks
        .iter()
        .map(|chunk| &chunk.v)
        .find(|c| !c.get().is_empty());
    if matches!(first, Some(Chunk::Normal(_))) {
        lower_initial(note)
    } else {
        note
    }
}

pub(super) fn lower_initial(mut note: String) -> String {
    if let Some(letter) = note.get_mut(..1) {
        letter.make_ascii_lowercase();
    }
    note
}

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

#[test]
fn mid_sentence_notes_respect_protected_names() {
    let rows = super::rows(
        "db.bib",
        r#"@article{a,note={An example},eid={e9}}
        @article{b,note={{NASA} data}}"#,
    )
    .unwrap();
    let cells: Vec<_> = rows[0].split('\t').collect();
    assert_eq!(cells[14], "An example");
    assert_eq!(&cells[30..32], &["e9", "an example"]);
    assert_eq!(rows[1].split('\t').nth(31), Some("NASA data"));
}
