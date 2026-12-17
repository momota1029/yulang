//! Opt-in wall-clock boundaries. No clock reads inside a paragraph or glyph loop.
use std::time::Instant;
use yu_core::typeset::pdf::mixed::BookPhase;

#[derive(Default)]
pub(super) struct Timing {
    last: Option<Instant>,
    stages: Vec<(&'static str, u64)>,
}

impl Timing {
    pub fn new(enabled: bool) -> Self {
        Self {
            last: enabled.then(Instant::now),
            stages: Vec::new(),
        }
    }

    pub fn end(&mut self, stage: &'static str) {
        if let Some(last) = &mut self.last {
            let now = Instant::now();
            self.stages.push((stage, (now - *last).as_nanos() as u64));
            *last = now;
        }
    }

    pub fn book(&mut self, phase: BookPhase) {
        self.end(match phase {
            BookPhase::Fonts => "body_fonts",
            BookPhase::Lines => "lines",
            BookPhase::Pages => "pagination",
            BookPhase::Drawing => "drawing",
        });
    }

    pub fn report(mut self) {
        if self.last.is_some() {
            self.end("write");
            eprintln!(
                "timings_ns {}",
                serde_json::to_string(&self.stages).unwrap()
            );
        }
    }
}
