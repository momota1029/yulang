//! §4.5. Enum parameters in declaration order.
use super::*;

impl Graph {
    // One port per type parameter, including those absent from this
    // constructor. Two variants may refer to the same parameter.
    pub(super) fn enumeration(
        &mut self,
        owner: usize,
        name: &str,
        items: &[Id],
        provided: bool,
    ) -> Id {
        let (kind, args) = if let [only] = items {
            (Nominal::Enum(owner), *only)
        } else {
            let args = self.port();
            self.product(
                args,
                items
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| (Field::Index(i), v))
                    .collect(),
                provided,
            );
            (Nominal::MultiEnum(owner), args)
        };
        self.variant(
            Head {
                owner: kind,
                name: name.into(),
                layout: None,
            },
            args,
            provided,
        )
    }
}
