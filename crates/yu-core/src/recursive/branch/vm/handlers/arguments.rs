//! Materialize the immutable reply only after the host accepts args::get.
//! The leaf is its own exact key, including entry order and empty strings.
use super::super::{Value, lists::List};

#[derive(Clone, Default)]
pub(crate) struct Arguments(pub(super) List);

impl Arguments {
    // Keep decimal words out of the key. Only complete, bounded text
    // replies participate in the last-arguments cache.
    pub(crate) fn with_metrics(args: &[String], metrics: &[i32], cache: Option<&mut Self>) -> Self {
        if metrics.is_empty() {
            return Self::materialize(args, cache);
        }
        if let Some(last) = cache {
            *last = Self::default();
        }
        if let Some(column) = List::arguments(args, metrics) {
            return Self(column);
        }
        Self(List::leaf(
            args.iter()
                .map(|s| Value::Text(s.as_str().into()))
                .chain(metrics.iter().map(|n| Value::Text(n.to_string().into())))
                .collect(),
        ))
    }

    pub(crate) fn materialize(args: &[String], cache: Option<&mut Self>) -> Self {
        const MAX_ITEMS: usize = 4096;
        const MAX_BYTES: usize = 128 * 1024;
        let make = || {
            if args.len() > MAX_ITEMS
                && let Some(column) = List::arguments(args, &[])
            {
                return Self(column);
            }
            Self(List::leaf(
                args.iter()
                    .map(|s| Value::Text(s.as_str().into()))
                    .collect(),
            ))
        };
        let Some(last) = cache else { return make() };
        let old = last.0.slice();
        if old.len() == args.len()
            && old
                .iter()
                .zip(args)
                .all(|(v, s)| matches!(v, Value::Text(t) if **t == **s))
        {
            return last.clone();
        }
        let reply = make();
        // Keep at most one bounded reply in a reusable script image.
        // Reentrant and one-shot runs never retain arguments here.
        *last = if args.len() <= MAX_ITEMS
            && args.iter().map(String::len).sum::<usize>() <= MAX_BYTES
        {
            reply.clone()
        } else {
            Self::default()
        };
        reply
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn metrics_follow_the_header_as_decimal_text_even_on_the_leaf_fallback() {
        let mut last = Arguments::default();
        let numbers = [i32::MIN, -1, 0, 1, 10, 999, i32::MAX];
        for prefix in ["紙".to_owned(), "x".repeat(1024)] {
            let header = [String::new(), prefix];
            let mut complete = header.to_vec();
            complete.extend(numbers.iter().map(i32::to_string));
            let cached = Arguments::materialize(&complete, Some(&mut last));
            let generated = Arguments::with_metrics(&header, &numbers, Some(&mut last));
            assert!(last.0.slice().is_empty());
            assert_eq!(generated.0.fields().is_some(), header[1].len() < 1024);
            assert_eq!(cached.0.slice(), generated.0.slice());
            let next = Arguments::with_metrics(&header, &[0, 1], None);
            assert_ne!(next.0.slice(), generated.0.slice());
            assert_eq!(cached.0.slice(), generated.0.slice());
        }
    }

    #[test]
    fn reuse_requires_every_argument_in_order_and_never_overwrites_a_live_reply() {
        let mut last = Arguments::default();
        let args = ["紙".to_owned(), String::new(), "12".into()];
        let first = Arguments::materialize(&args, Some(&mut last));
        let again = Arguments::materialize(&args.clone(), Some(&mut last));
        assert!(std::ptr::eq(first.0.slice(), again.0.slice()));
        let mut changed = args.clone();
        changed.swap(0, 1);
        for items in [
            &changed[..],
            &args[..2],
            &args[..0],
            &["3".into(), "".into(), "12".into()],
        ] {
            let actual = Arguments::materialize(items, Some(&mut last));
            assert_eq!(
                actual.0.slice(),
                Arguments::materialize(items, None).0.slice()
            );
        }
        assert_eq!(
            first.0.slice(),
            Arguments::materialize(&args, None).0.slice()
        );
    }

    #[test]
    fn long_argument_lists_preserve_bytes_empty_fields_and_independent_replies() {
        let mut last = Arguments::default();
        let mut words: Vec<_> = (0..4097)
            .map(|i| ["", " -- ", "a\nb", "☁", "\r\n", "a\0z", "e\u{301}"][i % 7].to_owned())
            .collect();
        let _ = Arguments::materialize(&["small".into()], Some(&mut last));
        let first = Arguments::materialize(&words, Some(&mut last));
        assert!(last.0.slice().is_empty());
        assert!(
            first
                .0
                .fields()
                .unwrap()
                .eq(words.iter().map(String::as_str))
        );
        words[4096] = "changed".into();
        let second = Arguments::materialize(&words, None);
        assert!(
            second
                .0
                .fields()
                .unwrap()
                .eq(words.iter().map(String::as_str))
        );
        assert_ne!(first.0.slice(), second.0.slice());
        let expected = words
            .iter()
            .map(|s| Value::Text(s.as_str().into()))
            .collect::<Vec<_>>();
        assert_eq!(second.0.slice(), expected);

        let long = vec!["語".repeat(32); 4097];
        let wide = Arguments::materialize(&long, Some(&mut last));
        assert!(wide.0.fields().is_none());
        assert!(last.0.slice().is_empty());
        assert!(
            wide.0
                .slice()
                .iter()
                .zip(&long)
                .all(|(v, s)| matches!(v, Value::Text(t) if **t == **s))
        );
    }

    #[test]
    fn oversized_replies_are_returned_in_full_and_not_retained() {
        let mut last = Arguments::default();
        for items in [vec![String::new(); 4097], vec!["文".repeat(45000)]] {
            let _ = Arguments::materialize(&["x".into()], Some(&mut last));
            let full = Arguments::materialize(&items, Some(&mut last));
            assert_eq!(full.0.slice().len(), items.len());
            assert!(last.0.slice().is_empty());
        }
    }
}
