//! Materialize the immutable reply only after the host accepts args::get.
//! The leaf is its own exact key, including entry order and empty strings.
use super::super::{Value, lists::List};

#[derive(Clone, Default)]
pub(crate) struct Arguments(pub(super) List);

impl Arguments {
    pub(crate) fn materialize(args: &[String], cache: Option<&mut Self>) -> Self {
        const MAX_ITEMS: usize = 4096;
        const MAX_BYTES: usize = 128 * 1024;
        let make = || {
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
