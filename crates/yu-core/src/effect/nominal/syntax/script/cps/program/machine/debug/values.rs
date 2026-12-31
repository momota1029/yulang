//! Read-only handles to register values. Cloning a handle shares the
//! underlying storage and keeps the borrow tied to the current stop.
use super::V;
use std::{marker::PhantomData, ops::Range};

#[derive(Clone)]
pub struct DebugValue<'a> {
    value: V,
    stop: PhantomData<&'a ()>,
}

impl DebugValue<'_> {
    pub(super) fn new(value: V) -> Self {
        Self {
            value,
            stop: PhantomData,
        }
    }

    pub fn preview(&self) -> String {
        preview(&self.value)
    }

    pub fn named_len(&self) -> usize {
        match &self.value {
            V::Record(fields, _) => fields.len(),
            V::Struct(data, _) if !data.layout.positional => data.fields.len(),
            V::Variant(tag, _) => usize::from(tag.1.is_some()),
            V::Node(_) | V::WideNode(_) => 1,
            _ => 0,
        }
    }

    pub fn indexed_len(&self) -> usize {
        match &self.value {
            V::Struct(data, _) if !data.layout.positional => 0,
            value => value.len().unwrap_or(0),
        }
    }

    /// Each product has either named or indexed children. Index the
    /// original sequence directly, including when it is a range or slice.
    pub fn children(&self, range: Range<usize>) -> Vec<(String, Self)> {
        let field = |name: &str, value: &V| (name.to_owned(), Self::new(value.clone()));
        match &self.value {
            V::Record(fields, _) => fields
                .iter()
                .skip(range.start)
                .take(range.len())
                .map(|(name, value)| field(name, value))
                .collect(),
            V::Struct(data, _) if !data.layout.positional => data
                .layout
                .keys
                .iter()
                .zip(&data.fields)
                .skip(range.start)
                .take(range.len())
                .map(|(name, value)| field(name, value))
                .collect(),
            v if range.contains(&0) && v.variant_tag().is_some() => v
                .variant_payload()
                .into_iter()
                .map(|v| ("payload".to_owned(), Self::new(v)))
                .collect(),
            value => (range.start..range.end.min(self.indexed_len()))
                .filter_map(|i| value.at(i).ok().map(|v| (format!("[{i}]"), Self::new(v))))
                .collect(),
        }
    }
}

fn preview(value: &V) -> String {
    if let Ok(text) = value.text() {
        let end = text.floor_char_boundary(512.min(text.len()));
        return format!(
            "{:?}{}",
            &text[..end],
            if end < text.len() { "…" } else { "" }
        );
    }
    if value.is_list()
        && let Ok(n) = value.len()
        && n > 32
    {
        return format!("[…] ({n})");
    }
    if !small(value, &mut 128) {
        return "…".into();
    }
    let mut out = String::new();
    if value.show(&mut out).is_err() {
        return "<value>".into();
    }
    if out.len() > 1024 {
        out.truncate(out.floor_char_boundary(1024));
        out.push('…');
    }
    out
}

// Bound nested products before invoking the ordinary renderer. A small
// record can itself contain a range backed by millions of elements.
fn small(value: &V, remaining: &mut usize) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    match value {
        V::Dense(_) => false,
        V::Record(fields, _) => fields.values().all(|v| small(v, remaining)),
        V::Struct(data, _) => data.fields.iter().all(|v| small(v, remaining)),
        V::Variant(tag, _) => tag.1.as_ref().is_none_or(|v| small(v, remaining)),
        v if let Some((_, fields)) = v.node_parts() => {
            if *remaining == 0 {
                return false;
            }
            *remaining -= 1;
            fields.iter().all(|v| small(v, remaining))
        }
        V::Tuple(items, _) => items.iter().all(|v| small(v, remaining)),
        v if v.is_list() => v.len().is_ok_and(|n| {
            n <= *remaining && (0..n).all(|i| v.at(i).is_ok_and(|x| small(&x, remaining)))
        }),
        _ => !value.text().is_ok_and(|text| text.len() > 1024),
    }
}
