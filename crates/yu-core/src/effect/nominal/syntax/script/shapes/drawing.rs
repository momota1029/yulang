//! Renumber references within a closed math drawing. The next id increases
//! by one per stored command. Numeric glyph slots, dimensions and colors
//! are never id references. Unknown commands must go back to the worker.
use std::{borrow::Cow, fmt::Write, sync::Arc};

pub(super) struct Drawing {
    pub first: usize,
    pub commands: Box<str>,
    pub answer: Arc<str>,
}

impl Drawing {
    pub fn at(&self, first: usize) -> Option<(Cow<'_, str>, Arc<str>)> {
        if self.first == first {
            return Some((Cow::Borrowed(&self.commands), self.answer.clone()));
        }
        let (next, result) = self.answer.split_once('\t')?;
        let next: usize = next.parse().ok()?;
        let mut commands = String::with_capacity(self.commands.len());
        let mut cursor = self.first;
        let id = |text: &str, limit: usize| {
            let index = text.parse::<usize>().ok()?;
            if index >= limit {
                return None;
            }
            first.checked_add(index.checked_sub(self.first)?)
        };
        for line in self.commands.lines() {
            let mut fields = line.split(' ');
            let op = fields.next()?;
            match op {
                "pair" | "shift" | "paint" | "mlink" | "mjump" | "vstack" => {
                    let args = if op == "pair" {
                        6
                    } else if op == "mjump" || op == "vstack" {
                        8
                    } else if op == "mlink" {
                        5
                    } else if op == "paint" {
                        4
                    } else {
                        3
                    };
                    commands.push_str(op);
                    for i in 0..args {
                        let field = fields.next()?;
                        commands.push(' ');
                        if i == 0 || (op == "pair" && i == 3) {
                            write!(commands, "{}", id(field, cursor)?).ok()?;
                        } else {
                            commands.push_str(field);
                        }
                    }
                    if fields.next().is_some() {
                        return None;
                    }
                }
                "sized" | "stroke" | "mtext" | "blank" => commands.push_str(line),
                _ => return None,
            }
            commands.push('\n');
            cursor = cursor.checked_add(1)?;
        }
        if cursor != next {
            return None;
        }
        let mut fields = result.split('\t');
        let next_id = first.checked_add(next.checked_sub(self.first)?)?;
        let mut answer = format!("{next_id}\t{}", id(fields.next()?, next)?);
        for _ in 0..4 {
            answer.push('\t');
            answer.push_str(fields.next()?);
        }
        let parts = fields.next()?;
        if fields.next().is_some() {
            return None;
        }
        answer.push('\t');
        if !parts.is_empty() {
            // (id width up down kind gap)* followed by id width up down.
            let mut count = 0;
            for (i, field) in parts.split(' ').enumerate() {
                if i > 0 {
                    answer.push(' ');
                }
                if i % 6 == 0 {
                    write!(answer, "{}", id(field, next)?).ok()?;
                } else {
                    answer.push_str(field);
                }
                count = i + 1;
            }
            if count % 6 != 4 {
                return None;
            }
        }
        Some((Cow::Owned(commands), answer.into()))
    }
}

#[test]
fn a_vertical_recipe_rebases_only_the_fallback_drawing() {
    let shape = Drawing {
        first: 9,
        commands: "sized 0 9 1000\nvstack 9 0 9 1000 3 10 875 3250\n".into(),
        answer: "11\t10\t875\t3250\t2750\t2\t".into(),
    };
    let (commands, answer) = shape.at(17).unwrap();
    assert_eq!(
        commands,
        "sized 0 9 1000\nvstack 17 0 9 1000 3 10 875 3250\n"
    );
    assert_eq!(&*answer, "19\t18\t875\t3250\t2750\t2\t");
}

#[test]
fn a_cached_link_rebases_only_its_child_not_its_metrics_or_numeric_label() {
    let shape = Drawing {
        first: 9,
        commands: "sized 9 10 11\nmlink 9 9 10 11 9\n".into(),
        answer: "11\t10\t9\t10\t11\t2\t".into(),
    };
    let (commands, answer) = shape.at(33).unwrap();
    assert_eq!(commands, "sized 9 10 11\nmlink 33 9 10 11 9\n");
    assert_eq!(&*answer, "35\t34\t9\t10\t11\t2\t");
    let page = Drawing {
        commands: "sized 9 10 11\nmjump 9 9 10 11 700 133 1490 sec_two\n".into(),
        ..shape
    };
    let (commands, _) = page.at(33).unwrap();
    assert_eq!(
        commands,
        "sized 9 10 11\nmjump 33 9 10 11 700 133 1490 sec_two\n"
    );
}

#[test]
fn renumbers_only_preceding_siblings_and_answer_sites() {
    let mut shape = Drawing {
        first: 9,
        commands:
            "sized 9 10 11\nmtext 9 10\npair 9 9 10 10 9 0\nshift 11 10 10\npaint 12 11 12 13\n"
                .into(),
        answer: "14\t13\t10\t11\t12\t9\t9 11 12 13 rel 9 11 10 9 10".into(),
    };
    let (commands, answer) = shape.at(0).unwrap();
    assert_eq!(
        commands,
        "sized 9 10 11\nmtext 9 10\npair 0 9 10 1 9 0\nshift 2 10 10\npaint 3 11 12 13\n"
    );
    assert_eq!(&*answer, "5\t4\t10\t11\t12\t9\t0 11 12 13 rel 9 2 10 9 10");
    assert_eq!(shape.at(9).unwrap().0, &*shape.commands);
    for invalid in ["shift 8 0 0", "shift 9 0 0", "new 9 9 0", "pair 10 0 0"] {
        shape.commands = format!("{invalid}\nblank\nblank\nblank\nblank\n").into();
        assert!(shape.at(30).is_none());
    }
}
