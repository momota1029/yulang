//! ScriptPrerequisites.query_exact. The same traversal handles inferred
//! type ports and closed argument layouts. A pending premise suspends
//! its parent. Only finished evidence may supply a value or row.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super) enum Output {
    Direct(Column),
    Child(usize),
}

#[derive(Clone, Debug)]
pub(in super::super) enum Row {
    Fixed(Arc<[rows::Operation]>),
    Child(usize, usize),
}

#[derive(Clone, Copy)]
pub(in super::super) enum ValueOf<T> {
    Fixed(Base),
    Input(T),
}

#[derive(Clone)]
pub(in super::super) struct Answer<T> {
    pub value: ValueOf<T>,
    pub height: usize,
    pub rows: Arc<[Row]>,
}

pub(in super::super) enum Found<'a, T> {
    Given(Answer<T>),
    Rule(&'a Dictionary),
}

pub(in super::super) trait Inputs<T: Copy> {
    fn identity(&self, input: T) -> usize;
    fn lookup(&self, input: T, role: u64, key: Base) -> Result<Found<'_, T>, Selection>;
    fn parameter(&self, input: T, index: usize) -> Result<T, Selection>;
    fn premise(&self, input: T, need: &Need) -> Result<T, Selection> {
        self.parameter(input, need.param)
    }
    fn atom(&self, input: T) -> Result<Base, Selection>;
}

type Goal = (usize, u64, Base);
struct Frame<'a, T> {
    input: T,
    goal: Goal,
    rule: &'a Dictionary,
    children: Vec<Answer<T>>,
}

impl<'a, T: Copy> Frame<'a, T> {
    fn finish(&self, env: &impl Inputs<T>) -> Result<Answer<T>, Selection> {
        let value = match self.rule.output {
            Output::Direct(Column::Fixed(b)) => ValueOf::Fixed(b),
            Output::Direct(Column::Parameter(i)) => ValueOf::Input(env.parameter(self.input, i)?),
            Output::Child(j) => self.children[j].value,
        };
        let rows = if self.rule.needs.is_empty() {
            self.rule.rows.clone()
        } else {
            self.rule
                .rows
                .iter()
                .map(|r| match r {
                    Row::Fixed(_) => r.clone(),
                    Row::Child(j, k) => self.children[*j].rows[*k].clone(),
                })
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
    key: Base,
) -> Result<Answer<T>, Selection> {
    let rule = match env.lookup(input, role, key)? {
        Found::Given(answer) => return Ok(answer),
        Found::Rule(rule) => rule,
    };
    let root = Frame {
        input,
        goal: (env.identity(input), role, key),
        rule,
        children: Vec::new(),
    };
    if rule.needs.is_empty() {
        return root.finish(env);
    }
    let mut active = HashSet::from([root.goal]);
    let mut done = HashMap::<Goal, Answer<T>>::new();
    let mut stack = vec![root];
    loop {
        let frame = stack.last_mut().unwrap();
        if let Some(need) = frame.rule.needs.get(frame.children.len()) {
            let t = env.premise(frame.input, need)?;
            let child = (env.identity(t), need.role.id, need.key);
            let answer = if let Some(cached) = done.get(&child) {
                cached.clone()
            } else {
                if !active.insert(child) {
                    return Err(Selection::Conflict);
                }
                match env.lookup(t, need.role.id, need.key)? {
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
            if let Some(expected) = need.expected {
                let actual = match answer.value {
                    ValueOf::Fixed(b) => b,
                    ValueOf::Input(t) => env.atom(t)?,
                };
                if expected != actual {
                    return Err(Selection::Conflict);
                }
            }
            frame.children.push(answer);
        } else {
            let frame = stack.pop().unwrap();
            let answer = frame.finish(env)?;
            if stack.is_empty() {
                return Ok(answer);
            }
            active.remove(&frame.goal);
            done.insert(frame.goal, answer);
        }
    }
}
