//! Resolve bounds against the text in this activation. String offsets
//! count extended grapheme clusters. Iteration also accepts negative
//! endpoints, so validate the original endpoints only on an index.
use super::*;
use crate::recursive::branch::primitive;

impl Interval {
    pub(super) fn bounds(&self, s: &str) -> Run<(usize, usize)> {
        let bad = || RuntimeError::Abort("string range out of bounds".into());
        let start = usize::try_from(&self.first).map_err(|_| bad())?;
        if self.exclude && start == 0 {
            return Err(bad());
        }
        let stop = match &self.end {
            Some(n) => usize::try_from(n)
                .ok()
                .and_then(|i| i.checked_add(usize::from(self.inclusive)))
                .ok_or_else(bad)?,
            None => primitive::length(s),
        };
        primitive::slice(s, start, stop).ok_or_else(bad)
    }
}

impl V {
    pub(in super::super) fn text(&self) -> Run<&str> {
        if let V::Scalar(v) = self
            && let Value::Text(s) = v.as_ref()
        {
            Ok(s)
        } else {
            Err(Invalid)
        }
    }

    pub(in super::super) fn splice(&self, span: &Interval, value: &V) -> Run<V> {
        let source = self.text()?;
        let (start, stop) = span.bounds(source)?;
        let item = value.text()?;
        let mut out = String::new();
        out.try_reserve_exact((source.len() - (stop - start)).saturating_add(item.len()))
            .map_err(|_| RuntimeError::Abort("string too large".into()))?;
        out.push_str(&source[..start]);
        out.push_str(item);
        out.push_str(&source[stop..]);
        Ok(V::pack(Value::Text(out.into())))
    }
}
