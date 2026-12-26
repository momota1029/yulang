//! A tag selects a payload column. Typecheck all of its rows, including
//! guards, before concluding the tag is covered (§3b.4). Source order
//! in each column is the same as in the ordinary case evaluator.
use super::*;
use std::collections::BTreeMap;

struct Column {
    value: Id,
    arms: Vec<Arm>,
}

impl Source<'_, '_> {
    pub(super) fn symbol_arms(
        &mut self,
        block: &Node,
        arms: Vec<Arm>,
        subject: Id,
        now: Id,
    ) -> Option<Id> {
        let declared = self.g.symbol_payloads(subject);
        let mut columns = BTreeMap::new();
        let mut wildcard = Vec::new();
        for mut arm in arms {
            let pat = pattern::ungroup(arm.pattern.as_ref()?);
            let mut fields = pat.children();
            let tag = fields.next()?;
            if tag.kind() == K::IdentifierPattern
                && plain_identifier(&tag) == Some("_")
                && fields.next().is_none()
            {
                wildcard.push(arm);
                continue;
            }
            if tag.kind() != K::SymbolPattern {
                return None;
            }
            // Check names on the original pattern. Projecting the payload
            // first loses the site of an alias that repeats a binder.
            self.d
                .check_ordinary_choice(&pat)
                .map_err(|error| self.schedule.invalid = Some(self.d.locate(&pat, error)))
                .ok()?;
            let key = Field::Name(identifier(&tag).ok()?);
            let column = columns.entry(key.clone()).or_insert_with(|| {
                let value = declared
                    .as_ref()
                    .and_then(|tags| tags.get(&key))
                    .copied()
                    .unwrap_or_else(|| self.g.port());
                Column {
                    value,
                    arms: Vec::new(),
                }
            });
            // An omitted argument on a tag requires unit. Keep the
            // actual tag node as its location, without inventing "_".
            arm.pattern = Some(match fields.next() {
                None => tag,
                Some(tail)
                    if matches!(
                        tail.kind(),
                        K::PatternMlApplicationTail | K::PatternCallTail
                    ) && fields.next().is_none() =>
                {
                    one(&tail, K::Pattern).ok()?
                }
                _ => return None,
            });
            column.arms.push(arm);
        }
        let fallback = wildcard.iter().any(|arm| arm.guard.is_none());
        if let Some(allowed) = &declared {
            if !fallback && allowed.keys().any(|name| !columns.contains_key(name)) {
                self.schedule.invalid =
                    Some(self.d.locate(block, error(block, Cause::NonExhaustiveCase)));
                return None;
            }
        } else if !fallback {
            let fields = columns
                .iter()
                .map(|(name, col)| (name.clone(), col.value))
                .collect();
            let expected = super::super::symbols::reader(self.g, fields);
            self.g.flow(subject, expected);
        } else {
            // An open remainder cannot be replaced by a closed demand.
            return None;
        }
        let result = self.g.port();
        let mut join = None;
        for arm in wildcard {
            if let Some(test) = &arm.guard {
                self.test_expression(now, test)?;
            }
            let value = self.branch(&arm.body, now, &mut join)?;
            self.g.flow(value, result);
        }
        for (name, column) in columns {
            // A foreign arm still has to typecheck, but it cannot leave
            // this closed subject uncovered.
            let absent = declared
                .as_ref()
                .is_some_and(|tags| !tags.contains_key(&name));
            self.value_arms(
                &column.arms,
                column.value,
                result,
                now,
                self.position,
                Some(self.params),
                if fallback || absent {
                    Values::WithFallback
                } else {
                    Values::Case
                },
            )?;
        }
        self.g.note_branch_join(result);
        Some(result)
    }
}
