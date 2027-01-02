// Included in checkpoint::study in the diagnostic archive only.
// Take the entire Book out of the cache before touching any of its fields.
// Its first-stage owner stays in RECENT, and the worker exits after census.
use super::*;

pub(super) fn release(
    book: Rc<Book>,
    reverse: bool,
    live: fn() -> u64,
    emit: fn(&'static str, u64),
) {
    let before = live();
    let mut book = Rc::try_unwrap(book).ok().expect("sole owner");
    let mut count = [0u64; 16];
    for step in &book.steps {
        let v = &step.answers;
        count[0] += v.capacity() as u64;
        count[1] += v.len() as u64;
        for answer in v.iter().flatten() {
            count[2] += 1;
            count[3] += u64::from(!answer.eligible);
            let p = &answer.changes;
            count[4] += u64::from(live_calls(&p.headers, &p.plans) != p.live_calls);
            count[5] += u64::from(answer.seen.reads.iter().any(|r| {
                r.body.is_none() || r.old.as_ref().is_some_and(|w| w.strong_count() == 0)
            }));
            count[6] += answer.seen.reads.len() as u64;
            count[7] += answer.seen.reads.capacity() as u64;
            count[8] += p.plans.local_groups.len() as u64;
            count[9] += local_schemes(&p.plans).count() as u64;
            count[10] += answer.seen.stored.len() as u64;
            for x in answer.seen.stored.values().flatten() {
                count[11] += x.len() as u64;
                count[12] += x.capacity() as u64;
            }
            count[13] += p
                .headers
                .iter()
                .filter_map(|h| h.scheme.as_ref())
                .filter(|s| Arc::strong_count(s) == 1)
                .count() as u64;
            count[14] += u64::from(answer.captures);
            count[15] += u64::from(
                answer.eligible
                    && p.live_calls == live_calls(&p.headers, &p.plans)
                    && !answer.seen.reads.iter().any(|r| {
                        r.body.is_none() || r.old.as_ref().is_some_and(|w| w.strong_count() == 0)
                    }),
            );
        }
    }
    for (k, n) in [
        "capacity",
        "slots",
        "present",
        "ineligible",
        "lost_calls",
        "lost_read",
        "reads",
        "read_capacity",
        "local_groups",
        "local_schemes",
        "queries",
        "text_len",
        "text_capacity",
        "sole_scheme",
        "with_captures",
        "possible",
    ]
    .into_iter()
    .zip(count)
    {
        emit(k, n);
    }
    emit("size_slot", size_of::<Option<Answer>>() as u64);
    emit("size_decisions", size_of::<Decisions>() as u64);
    emit("size_scheme", size_of::<Scheme>() as u64);
    let mut totals = [0; 13];
    let mut end = before;
    let mut note = |i: usize| {
        let now = live();
        totals[i] += end.checked_sub(now).unwrap();
        end = now;
    };
    note(0);
    for i in 1..=6 {
        let part = if reverse { 7 - i } else { i };
        for step in &mut book.steps {
            if part == 1 {
                drop(std::mem::take(&mut step.group));
            }
            for a in step.answers.iter_mut().flatten() {
                let p = &mut a.changes;
                match part {
                    2 => drop(std::mem::take(&mut a.seen.reads)),
                    3 => drop(std::mem::take(&mut a.seen.stored)),
                    4 => drop(std::mem::take(&mut p.plans.local_groups)),
                    5 => {
                        let groups = std::mem::take(&mut p.plans.local_groups);
                        drop(std::mem::take(&mut p.plans));
                        p.plans.local_groups = groups;
                    }
                    6 => {
                        for header in std::mem::take(&mut p.headers) {
                            if let Some(s) = header.scheme {
                                note(6);
                                if let Ok(s) = Arc::try_unwrap(s) {
                                    note(6);
                                    drop(s.dispatch);
                                    note(7);
                                    drop(s.captures);
                                    note(8);
                                    drop(s.program);
                                    note(9);
                                    drop(s.ty);
                                    note(10);
                                    drop(s.template);
                                    note(11);
                                }
                                note(6);
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
        if part == 1 {
            drop(book.tables.take());
        }
        note(part);
    }
    drop(book);
    note(12);
    assert_eq!(totals.iter().sum::<u64>(), before - live());
    for (k, n) in [
        "book", "sites", "reads", "queries", "locals", "plans", "headers", "dispatch", "captures",
        "opening", "type", "template", "buffers",
    ]
    .into_iter()
    .zip(totals)
    {
        emit(k, n);
    }
}
