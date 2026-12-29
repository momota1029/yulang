//! Read-only operations available during inline layout. Page and Here
//! return logical numbers. Pages counts the slides in a presentation,
//! independent of its reveal steps, or the sheets of a regular document.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub enum Query {
    Reference,
    Page,
    Here,
    Pages,
    /// Advance of an unbroken label in thousandths of a point.
    Width,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Answer {
    Text(String),
    Number(i64),
}

pub type Ask<'a> = dyn FnMut(Query, &str) -> Result<Answer, String> + 'a;

/// Implementations must be deterministic for a given id and answers.
/// Replaying the same computation may be skipped or repeated.
pub trait Evaluate {
    fn evaluate(&self, id: usize, ask: &mut Ask<'_>) -> Result<String, String>;
}
