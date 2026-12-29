//! The portable image omits fields in human-readable form. For this
//! private, build-local stream, always write each field in order.
use super::*;

type Field<T> = Option<(Union, Option<Nominal>, T)>;
type Row<T> = [Field<T>; KINDS.len()];

impl Image {
    pub(crate) fn save_print(&self, mut output: impl std::io::Write) -> Option<()> {
        postcard::to_io(
            &(self.initializers, &self.layouts, self.bodies.len()),
            &mut output,
        )
        .ok()?;
        for body in self.bodies.iter() {
            let row: Row<_> = std::array::from_fn(|i| {
                body.entries[i]
                    .as_ref()
                    .map(|e| (e.returns, e.nominal.clone(), e.calls.as_slice()))
            });
            postcard::to_io(&(&body.code, row), &mut output).ok()?;
        }
        Some(())
    }

    pub(crate) fn load_print(input: &[u8]) -> Option<Self> {
        let ((initializers, layouts, len), mut rest): ((usize, Layouts, usize), _) =
            postcard::take_from_bytes(input).ok()?;
        if initializers > len || len > rest.len() / (KINDS.len() + 1) {
            return None;
        }
        let mut bodies = Vec::new();
        for _ in 0..len {
            let ((code, row), tail): ((Vec<Instruction>, Row<Vec<usize>>), _) =
                postcard::take_from_bytes(rest).ok()?;
            rest = tail;
            let entries = row
                .map(|entry| {
                    entry.map(|(returns, nominal, calls)| Entry {
                        returns,
                        nominal,
                        calls,
                    })
                })
                .into();
            bodies.push(Body { code, entries });
        }
        rest.is_empty().then(|| Self {
            initializers,
            layouts,
            bodies: bodies.into(),
        })
    }
}
