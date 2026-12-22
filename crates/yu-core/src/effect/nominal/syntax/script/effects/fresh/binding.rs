//! A declaration fixes the positions needed by Open. At Make the
//! actual pattern bindings exist, including any selected defaults.
//! These private slots never overwrite inputs of another binding.
use super::*;
use rows::Capture;

impl Driver<'_> {
    pub(super) fn capture_slots(&mut self, shape: &Capture) -> Data {
        match shape {
            Capture::Parameter => unreachable!("parameter slots are already allocated"),
            Capture::Value | Capture::Scalar => Data::Pending(self.pending(lists::center(&[]))),
            Capture::Unit => Data::unit(),
            Capture::Tuple(fields) => {
                Data::Tuple(fields.iter().map(|x| self.capture_slots(x)).collect())
            }
            Capture::Record(fields) => Data::Record(
                None,
                Rc::new(
                    fields
                        .iter()
                        .map(|(k, v)| (k.clone(), self.capture_slots(v)))
                        .collect(),
                ),
            ),
            Capture::Optional(field) => Data::optional(
                self.capture_slots(&Capture::Value),
                self.capture_slots(field),
            ),
        }
    }

    pub(super) fn capture_binding(
        &mut self,
        slots: &Data,
        actual: &Data,
        site: &Node,
    ) -> Check<()> {
        match (slots, actual) {
            (
                Data::Pending(to),
                Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Sequence(_),
            ) => {
                let from = self
                    .port(actual.clone(), site)?
                    .slot()
                    .ok_or_else(|| mismatch(site))?;
                self.same_layout(*to, from, site)?;
                self.weak.ties.push((*to, from));
                self.steps.push(Step::Set { to: *to, from });
            }
            (Data::Tuple(xs), Data::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.capture_binding(x, y, site)?;
                }
            }
            (Data::Record(None, xs), Data::Record(None, ys)) if xs.len() == ys.len() => {
                let mut keys: Vec<_> = xs.keys().collect();
                keys.sort_unstable();
                for key in keys {
                    self.capture_binding(
                        &xs[key],
                        ys.get(key).ok_or_else(|| unsupported(site))?,
                        site,
                    )?;
                }
            }
            (Data::Optional(a), Data::Optional(b)) => {
                self.capture_binding(&a.0, &b.0, site)?;
                self.capture_binding(&a.1, &b.1, site)?;
            }
            _ => return Err(unsupported(site)),
        }
        Ok(())
    }
}
