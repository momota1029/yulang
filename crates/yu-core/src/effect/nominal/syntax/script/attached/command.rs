//! Materialize the selected representation before the method reads its
//! argument. In particular, a numeric conversion at return is too late
//! for a field displayed or compared by the body.
use super::*;
use evidence::ValueOf;

impl Driver<'_> {
    pub(super) fn command_argument(
        &mut self,
        key: &mut Data,
        cmd: &Command,
        answer: ValueOf<&Data>,
        site: &Node,
    ) -> Check<()> {
        let Data::Record(_, fields) = key else {
            return Err(mismatch(site));
        };
        let target = match answer {
            ValueOf::Fixed(base) => Some(base),
            ValueOf::Input(actual) => actual.upper_tag(),
            ValueOf::Nominal(_) | ValueOf::Sequence(..) => None,
        };
        let Some(target) = target else {
            // Structural answers have no primitive conversion.
            return Ok(());
        };
        let layout = self.attached.layouts[&cmd.name].clone();
        let direct = layout
            .parameters
            .iter()
            .enumerate()
            .filter(|(slot, _)| *slot != cmd.key)
            .flat_map(|(_, names)| names)
            .map(|name| (name, false));
        let lists = layout.list_slots.iter().flatten().map(|name| (name, true));
        for (name, list) in direct.chain(lists) {
            let value = Rc::make_mut(fields)
                .get_mut(name)
                .ok_or_else(|| mismatch(site))?;
            if matches!(value, Data::Never(_)) {
                continue;
            }
            if list {
                let Data::Sequence(i) = value else {
                    return Err(mismatch(site));
                };
                *i = self.pin_list(*i, target, site)?;
            } else {
                *value = match self.scalar_input(value.clone(), site) {
                    Data::Scalar(b, _) if b == target => continue,
                    Data::Scalar(b, expr) if b.below(target) => {
                        self.store(target, Expr::Ascribe(Union::atom(target), Box::new(expr)))
                    }
                    v => self.store(target, v.require(target, site)?),
                };
            }
        }
        Ok(())
    }
}
