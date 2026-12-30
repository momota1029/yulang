//! ScriptPrerequisites.query_exact. The same traversal handles inferred
//! type ports and closed argument layouts. A pending premise suspends
//! its parent. Only finished evidence may supply a value or row.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Output {
    // The whole input, with all its parameters, as a member result.
    Receiver,
    Direct(Column),
    Sequence(arrays::Container, Base),
    Nominal(usize),
    Child(usize),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Row {
    Fixed(Arc<[rows::Operation]>),
    Child(usize, usize),
}

impl Row {
    fn read<'a, T>(&'a self, children: &'a [Answer<T>]) -> &'a Row {
        match self {
            Self::Fixed(_) => self,
            Self::Child(j, k) => &children[*j].rows[*k],
        }
    }
}

#[derive(Clone, Copy)]
pub(in super::super) enum ValueOf<T> {
    Fixed(Base),
    Input(T),
    Sequence(arrays::Container, Base),
    Nominal(usize),
}

#[derive(Clone)]
pub(in super::super) struct Answer<T> {
    pub value: Option<ValueOf<T>>,
    pub height: usize,
    pub rows: Arc<[Row]>,
}

pub(in super::super) enum Found<'a, T> {
    Given(Answer<T>),
    Rule(&'a Dictionary),
}

// A declaration names a column by position. After substitution the
// lookup is keyed by a concrete atom or by an open method's rigid port.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum InputKey {
    Unary,
    Fixed(Base),
    Nominal(usize),
    ListField(usize, Upper),
    Rigid(usize),
}

pub(in super::super) trait Inputs<T: Copy> {
    fn cached(&self, _owner: usize, _role: u64, _key: InputKey) -> Option<Answer<T>> {
        None
    }
    fn remember(&self, _owner: usize, _role: u64, _key: InputKey, _answer: &Answer<T>) {}
    fn identity(&self, input: T) -> usize;
    fn nominal(&self, input: T) -> Option<(usize, usize)>;
    fn lookup(&self, input: T, role: u64, key: InputKey) -> Result<Found<'_, T>, Selection>;
    fn parameter(&self, input: T, index: usize) -> Result<T, Selection>;
    // Graph ports already collect all occurrences. In the specializer
    // a column may be represented by multiple fields.
    fn representatives(
        &self,
        input: T,
        index: usize,
        _link: impl FnMut(T, T) -> Result<(), Selection>,
    ) -> Result<T, Selection> {
        self.parameter(input, index)
    }
    fn premise(&self, input: T, need: &Need, _key: InputKey) -> Result<T, Selection> {
        self.parameter(input, need.param)
    }
    // Open answers name a row even when its upper limit is concrete.
    fn row_cap(&self, _i: usize, _k: usize) -> Option<&[rows::Operation]> {
        None
    }
    // Only covariant checks may use a scalar ceiling. Selecting a head
    // or proving two outputs equal requires their actual types.
    fn upper_atom(&self, input: T) -> Result<Base, Selection> {
        self.atom(input)
    }
    fn atom(&self, input: T) -> Result<Base, Selection>;
}

impl Signature {
    // A closed scalar or list head has no layout or child premises.
    // Its complete instance table travels with the generalized demand.
    pub(in super::super) fn closed_answer<T>(
        &self,
        input: &ReceiverKey,
    ) -> Result<Answer<T>, Selection> {
        self.field_answer(input, |_| None)
    }

    // RecordHead.projection. Select on the receiver alone. The selected
    // parameter then denotes the actual type of that field.
    pub(in super::super) fn field_answer<T>(
        &self,
        input: &ReceiverKey,
        field: impl FnOnce(&str) -> Option<T>,
    ) -> Result<Answer<T>, Selection> {
        let instance = self.unary_instance(input)?;
        let value = match instance.output {
            Some(Output::Direct(Column::Parameter(i))) => {
                let ReceiverKey::Record(keys) = &instance.input else {
                    return Err(Selection::Conflict);
                };
                Some(ValueOf::Input(
                    keys.get(i)
                        .and_then(|k| field(k))
                        .ok_or(Selection::Conflict)?,
                ))
            }
            Some(Output::Direct(Column::Fixed(b))) => Some(ValueOf::Fixed(b)),
            Some(Output::Sequence(kind, base)) => Some(ValueOf::Sequence(kind, base)),
            Some(Output::Nominal(id)) => Some(ValueOf::Nominal(id)),
            None => None,
            _ => return Err(Selection::Conflict),
        };
        Ok(Answer {
            value,
            rows: instance.rows.clone(),
            height: 0,
        })
    }
}

// Receivers.Sharing.exact. For a nullary receiver, the declaration
// determines the entire type. Other receivers keep their own ports
// (or closed value identities), even when they have the same owner.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) enum Receiver {
    Nullary(usize),
    Occurrence(usize),
}

impl Receiver {
    fn of<T: Copy>(env: &impl Inputs<T>, input: T) -> Self {
        match env.nominal(input) {
            Some((id, 0)) => Self::Nullary(id),
            _ => Self::Occurrence(env.identity(input)),
        }
    }
}

type Goal = (Receiver, u64, InputKey);

/// Finished answers are valid only while the receiver graph, rigid
/// assumptions and key projection stay fixed. Active paths stay local
/// to each root, so a suspended search cannot leave a spurious cycle.
pub(in super::super) type Completed<T> = HashMap<Goal, Answer<T>>;

struct Frame<'a, T> {
    input: T,
    goal: Goal,
    rule: &'a Dictionary,
    children: Vec<Answer<T>>,
}

impl<'a, T: Copy> Frame<'a, T> {
    // Discharge each edge exactly once, including caps on cached children.
    fn accept(&mut self, env: &impl Inputs<T>, answer: Answer<T>) -> Result<(), Selection> {
        let need = &self.rule.needs[self.children.len()];
        if let Some(Upper::Nominal(id)) = need.upper {
            agree(
                env,
                answer.value.ok_or(Selection::Conflict)?,
                ValueOf::Nominal(id),
            )?;
        }
        if let Some(Upper::Scalar(upper)) = need.upper {
            let actual = match answer.value.ok_or(Selection::Conflict)? {
                ValueOf::Fixed(b) => b,
                ValueOf::Input(t) => env.upper_atom(t)?,
                ValueOf::Nominal(_) | ValueOf::Sequence(..) => return Err(Selection::Conflict),
            };
            if !actual.below(upper) {
                return Err(Selection::Conflict);
            }
        }
        for (slot, cap) in need.row_upper.iter().enumerate() {
            if let Some(upper) = cap {
                let sent = answer.rows[slot].upper(env).ok_or(Selection::Open)?;
                if !row_bounds::included(sent, upper) {
                    return Err(Selection::Conflict);
                }
            }
        }
        if need.group < self.children.len() {
            agree(
                env,
                self.children[need.group].value.ok_or(Selection::Conflict)?,
                answer.value.ok_or(Selection::Conflict)?,
            )?;
        }
        self.children.push(answer);
        Ok(())
    }

    fn finish(&self, env: &impl Inputs<T>) -> Result<Answer<T>, Selection> {
        let value = match self.rule.output {
            Some(Output::Receiver) => Some(ValueOf::Input(self.input)),
            Some(Output::Direct(Column::Fixed(b))) => Some(ValueOf::Fixed(b)),
            Some(Output::Sequence(kind, base)) => Some(ValueOf::Sequence(kind, base)),
            Some(Output::Nominal(id)) => Some(ValueOf::Nominal(id)),
            Some(Output::Direct(Column::Parameter(i))) => {
                Some(ValueOf::Input(env.parameter(self.input, i)?))
            }
            Some(Output::Child(j)) => self.children[j].value,
            None => None,
        };
        let rows = if self.rule.needs.is_empty() {
            self.rule.rows.clone()
        } else {
            // Selection depends only on inputs. Check even a premise
            // unused by the method or by the parent projections.
            for (j, need) in self.rule.needs.iter().enumerate() {
                for (k, eq) in need.rows.iter().enumerate() {
                    if !matches!(eq, Row::Child(p,q) if (*p,*q) == (j,k))
                        && !eq
                            .read(&self.children)
                            .agrees(&self.children[j].rows[k], env)
                    {
                        return Err(Selection::Conflict);
                    }
                }
            }
            self.rule
                .rows
                .iter()
                .map(|r| r.read(&self.children).clone())
                .collect()
        };
        let height = self
            .children
            .iter()
            .map(|a| a.height + 1)
            .max()
            .unwrap_or(0);
        Ok(Answer {
            value,
            rows,
            height,
        })
    }
}

pub(in super::super) fn resolve<T: Copy>(
    env: &impl Inputs<T>,
    input: T,
    role: u64,
    key: InputKey,
    key_of: impl Fn(T) -> Result<InputKey, Selection>,
) -> Result<Answer<T>, Selection> {
    resolve_in(env, input, role, key, key_of, &mut Completed::new())
}

pub(in super::super) fn resolve_in<T: Copy>(
    env: &impl Inputs<T>,
    input: T,
    role: u64,
    key: InputKey,
    key_of: impl Fn(T) -> Result<InputKey, Selection>,
    done: &mut Completed<T>,
) -> Result<Answer<T>, Selection> {
    let goal = (Receiver::of(env, input), role, key);
    if let Some(answer) = done.get(&goal) {
        return Ok(answer.clone());
    }
    if let Receiver::Nullary(id) = goal.0
        && let Some(answer) = env.cached(id, role, key)
    {
        done.insert(goal, answer.clone());
        return Ok(answer);
    }
    let rule = match env.lookup(input, role, key)? {
        Found::Given(answer) => return Ok(answer),
        Found::Rule(rule) => rule,
    };
    let root = Frame {
        input,
        goal,
        rule,
        children: Vec::new(),
    };
    if rule.needs.is_empty() {
        let answer = root.finish(env)?;
        // Keep the single lookup path for ordinary, parameterized leaves.
        // Nullary declarations have no column to project from the caller.
        if let Receiver::Nullary(id) = goal.0 {
            env.remember(id, role, key, &answer);
            debug_assert!(!matches!(answer.value, Some(ValueOf::Input(_))));
            done.insert(goal, answer.clone());
        }
        return Ok(answer);
    }
    let mut active = HashSet::from([root.goal]);
    let mut stack = vec![root];
    loop {
        let frame = stack.last_mut().unwrap();
        if let Some(need) = frame.rule.needs.get(frame.children.len()) {
            let key = match need.key {
                PremiseKey::Unary => InputKey::Unary,
                PremiseKey::Fixed(b) => InputKey::Fixed(b),
                PremiseKey::Nominal(id) => InputKey::Nominal(id),
                PremiseKey::Parameter(i) => key_of(env.parameter(frame.input, i)?)?,
            };
            let t = env.premise(frame.input, need, key)?;
            if key == InputKey::Unary
                && env.nominal(t).is_none()
                && let InputKey::Fixed(b) = key_of(t)?
            {
                frame.accept(env, need.role.closed_answer(&ReceiverKey::Scalar(b))?)?;
                continue;
            }
            let child = (Receiver::of(env, t), need.role.id, key);
            let answer = if let Some(cached) = done.get(&child) {
                cached.clone()
            } else {
                if !active.insert(child) {
                    return Err(Selection::Conflict);
                }
                match env.lookup(t, need.role.id, key)? {
                    Found::Given(answer) => {
                        active.remove(&child);
                        answer
                    }
                    Found::Rule(rule) => {
                        stack.push(Frame {
                            input: t,
                            goal: child,
                            rule,
                            children: Vec::new(),
                        });
                        continue;
                    }
                }
            };
            frame.accept(env, answer)?;
        } else {
            let frame = stack.pop().unwrap();
            let answer = frame.finish(env)?;
            let Some(parent) = stack.last_mut() else {
                done.insert(frame.goal, answer.clone());
                return Ok(answer);
            };
            active.remove(&frame.goal);
            done.insert(frame.goal, answer.clone());
            parent.accept(env, answer)?;
        }
    }
}

// Equality is checked between complete answers, after input-only
// selection. A shared variable does not make the second row inherit
// the first, and an unresolved comparison cannot justify a new lookup.
pub(super) fn agree<T: Copy>(
    env: &impl Inputs<T>,
    a: ValueOf<T>,
    b: ValueOf<T>,
) -> Result<(), Selection> {
    use ValueOf::{Fixed, Input, Nominal, Sequence};
    if let (Fixed(left), Fixed(right)) = (a, b) {
        return (left == right).then_some(()).ok_or(Selection::Conflict);
    }
    let mut todo = vec![(a, b)];
    let mut seen = HashSet::new();
    while let Some((a, b)) = todo.pop() {
        let atoms = match (a, b) {
            (Sequence(a, x), Sequence(b, y)) if a == b && x == y => continue,
            (Sequence(..), _) | (_, Sequence(..)) => return Err(Selection::Conflict),
            (Nominal(a), Nominal(b)) if a == b => continue,
            (Nominal(id), Input(t)) | (Input(t), Nominal(id)) => {
                match env.nominal(t) {
                    Some((other, 0)) if other == id => continue,
                    None => {
                        env.atom(t)?;
                    }
                    _ => (),
                }
                return Err(Selection::Conflict);
            }
            (Nominal(_), _) | (_, Nominal(_)) => return Err(Selection::Conflict),
            (Fixed(a), Fixed(b)) => (a, b),
            (Fixed(b), Input(t)) | (Input(t), Fixed(b)) => (env.atom(t)?, b),
            (Input(t), Input(u)) => {
                let pair = (env.identity(t), env.identity(u));
                if pair.0 == pair.1 || !seen.insert(pair) {
                    continue;
                }
                match (env.nominal(t), env.nominal(u)) {
                    (Some((name, n)), Some((other, m))) if name == other && m == n => {
                        for i in 0..n {
                            let mut link = |a, b| {
                                todo.push((Input(a), Input(b)));
                                Ok(())
                            };
                            let left = env.representatives(t, i, &mut link)?;
                            let right = env.representatives(u, i, &mut link)?;
                            link(left, right)?;
                        }
                        continue;
                    }
                    (Some(_), Some(_)) => return Err(Selection::Conflict),
                    (None, None) => (env.atom(t)?, env.atom(u)?),
                    (None, Some(_)) => {
                        env.atom(t)?;
                        return Err(Selection::Conflict);
                    }
                    (Some(_), None) => {
                        env.atom(u)?;
                        return Err(Selection::Conflict);
                    }
                }
            }
        };
        if atoms.0 != atoms.1 {
            return Err(Selection::Conflict);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
