use super::*;
use progress::Verdict;

type ResultAt = Result<(), (usize, usize)>;

impl Answer {
    fn ordered(&self, frame: &Frame) -> ResultAt {
        for (ordinal, read) in self.seen.reads.iter().enumerate() {
            let Some(target) = read
                .body
                .as_ref()
                .and_then(|key| frame.index.declarations.get(key))
            else {
                return Err((4, ordinal));
            };
            match (target.inferred.get(), &read.old) {
                (None, None) => (),
                (Some(a), Some(b)) if std::ptr::eq(Arc::as_ptr(a), b.as_ptr()) => (),
                _ => return Err((5, ordinal)),
            }
        }
        Ok(())
    }

    pub(super) fn read_check(&self, frame: &Frame) -> ResultAt {
        let verdict = frame
            .listener
            .as_ref()
            .map_or(Verdict::Scan, |p| p.predict(frame.number, frame.next));
        let (answer, origin) = match verdict {
            Verdict::Scan => (self.ordered(frame), "scan"),
            Verdict::Accept => (Ok(()), "accept"),
            Verdict::Reject { ordinal, written } => {
                (Err((5, ordinal)), if written { "write" } else { "seed" })
            }
        };
        if signal::mode().shadow && verdict != Verdict::Scan {
            assert_eq!(answer, self.ordered(frame));
        }
        if trace() {
            let (reason, probes) = match answer {
                Ok(()) => (0, self.seen.reads.len()),
                Err((r, i)) => (r, i + 1),
            };
            eprintln!("decision {origin} {reason} {probes}");
        }
        answer
    }

    // On success we have just proved the *entire* read sequence, including
    // absences, against this immutable record. Its input ownership is fixed.
    // Retained local definitions may fill OnceCells, never exchange values.
    pub(super) fn calls_checked(&self, frame: &Frame) -> bool {
        let mode = signal::mode();
        let changes = &self.changes;
        let count = if mode.memo {
            local_schemes(&changes.plans).count()
        } else {
            0
        };
        let hit = mode.memo && self.checked_locals.get() == count;
        if trace() {
            eprintln!("owners_check {} {}", hit as u8, self.seen.reads.len());
        }
        if hit && !mode.shadow {
            return true;
        }
        let owners = changes
            .headers
            .iter()
            .filter_map(|h| h.scheme.as_ref())
            .chain(local_schemes(&changes.plans));
        let inputs = self.seen.reads.iter().filter_map(|r| {
            frame
                .index
                .declarations
                .get(r.body.as_ref()?)?
                .inferred
                .get()
        });
        let ok = graph::representations::study_calls(owners, inputs, &changes.plans);
        if hit {
            assert!(ok);
        }
        if ok && mode.memo {
            self.checked_locals.set(count);
        }
        ok
    }
}
