//! Frame boundaries are structural. Record paragraph ownership after
//! parsing each block, including panels that produced several paragraphs.
use super::Paragraph;
use std::collections::BTreeMap;
use yu_core::typeset::pdf::mixed::{Panel, Slide};

struct Breaks {
    fraction: f32,
    before: Vec<usize>,
    previous: Option<usize>,
}

#[derive(Default)]
pub(super) struct Slides {
    page: usize,
    step: usize,
    step_start: usize,
    open: bool,
    title: bool,
    at: usize,
    panel: Option<Panel>,
    image: bool,
    id: usize,
    breaks: BTreeMap<usize, Breaks>,
    counters: BTreeMap<usize, (bool, bool)>,
    source: std::collections::BTreeSet<usize>,
}

impl Slides {
    pub(super) fn current(&self) -> Option<usize> {
        self.open.then_some(self.page)
    }
    pub fn image(&mut self, count: usize) -> Result<Panel, &'static str> {
        let panel = self.panel.ok_or("image requires a placed rectangle")?;
        if self.at != count {
            return Err("image requires its own placed rectangle");
        }
        self.image = true;
        Ok(panel)
    }

    pub fn mark(
        &mut self,
        line: &str,
        paragraphs: &mut [Paragraph],
        placed: impl FnOnce(Panel),
    ) -> Result<bool, &'static str> {
        match line {
            "slide-start" if !self.open && self.at == paragraphs.len() => {
                self.open = true;
                self.step = 0;
                self.title = true;
            }
            "slide-title-end" if self.open && self.title => {
                self.flush(paragraphs);
                self.title = false;
                self.step_start = paragraphs.len();
            }
            _ if line.starts_with("slide-folio ") => {
                let label = &line["slide-folio ".len()..];
                let mode = label.strip_suffix("-plain").unwrap_or(label);
                if !self.open
                    || !self.title
                    || !matches!(mode, "frame" | "restart" | "appendix")
                    || self
                        .counters
                        .insert(self.page, (mode == "restart", mode != label))
                        .is_some()
                {
                    return Err("invalid slide numbering");
                }
            }
            "slide-pause" => {
                if self.breaks.contains_key(&self.page) {
                    return Err("pause and frame breaks cannot share a slide");
                }
                if !self.open
                    || self.title
                    || self.panel.is_some()
                    || self.step_start == paragraphs.len()
                {
                    return Err("pause requires content between slide steps");
                }
                self.flush(paragraphs);
                self.step += 1;
                self.step_start = paragraphs.len();
            }
            "slide-break" if self.open && !self.title && self.panel.is_none() => {
                let request = self
                    .breaks
                    .get_mut(&self.page)
                    .ok_or("break outside a flowing frame")?;
                request.before.push(paragraphs.len());
            }
            "slide-source" if self.open && !self.title && self.panel.is_none() => {
                self.source.insert(self.page);
            }
            _ if line.starts_with("slide-flow ") => {
                if !self.open
                    || self.title
                    || self.panel.is_some()
                    || self.step > 0
                    || self.breaks.contains_key(&self.page)
                {
                    return Err("invalid frame break setting");
                }
                let fraction = line["slide-flow ".len()..]
                    .parse::<f32>()
                    .ok()
                    .filter(|v| (0.0001..=1.).contains(v))
                    .ok_or("invalid frame fraction")?;
                self.breaks.insert(
                    self.page,
                    Breaks {
                        fraction,
                        before: vec![],
                        previous: None,
                    },
                );
            }
            "slide-end" if self.open && !self.title && self.panel.is_none() => {
                self.flush(paragraphs);
                if paragraphs
                    .last()
                    .and_then(|p| p.slide.as_deref())
                    .is_none_or(|s| s.page != self.page)
                {
                    return Err("empty slide");
                }
                if self.step != 0 && self.step_start == paragraphs.len() {
                    return Err("pause requires content between slide steps");
                }
                self.open = false;
                self.page += 1;
            }
            "place-end" if self.panel.is_some() => {
                if self.image && self.at + 1 != paragraphs.len() {
                    return Err("image requires its own placed rectangle");
                }
                self.image = false;
                if self.at == paragraphs.len() {
                    return Err("empty placed block");
                }
                self.flush(paragraphs);
                self.panel = None;
            }
            "slide-start" | "slide-title-end" | "slide-end" | "place-end" => {
                return Err("unbalanced slide or placed block");
            }
            _ if line.starts_with("place-start ") => {
                if !self.open || self.title || self.panel.is_some() {
                    return Err("place requires a slide body");
                }
                self.flush(paragraphs);
                let mut values = line.split_ascii_whitespace().skip(1);
                let mut number = || {
                    values
                        .next()
                        .and_then(|v| v.parse().ok())
                        .ok_or("invalid place coordinate")
                };
                let panel = Panel {
                    id: self.id,
                    x: number()?,
                    y: number()?,
                    width: number()?,
                    height: number()?,
                    wrap: values
                        .next()
                        .and_then(|v| v.parse().ok())
                        .ok_or("invalid place wrap flag")?,
                };
                if values.next().is_some() {
                    return Err("unexpected place field");
                }
                placed(panel);
                self.id += 1;
                self.panel = Some(panel);
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
    fn flush(&mut self, paragraphs: &mut [Paragraph]) {
        for p in &mut paragraphs[self.at..] {
            p.slide = Some(Box::new(Slide {
                page: self.page,
                step: self.step,
                title: self.title,
                panel: self.panel,
            }));
        }
        self.at = paragraphs.len();
    }
    pub fn number(&self, ps: &mut [Paragraph], fonts: yu_core::typeset::pdf::mixed::SlideFonts) {
        if self.counters.is_empty() {
            return;
        }
        for p in ps {
            if let Some(&(restart, plain)) =
                p.slide.as_ref().and_then(|s| self.counters.get(&s.page))
            {
                p.frame_counter(restart, plain, fonts);
            }
        }
    }
    pub fn finish(&self, paragraphs: usize) -> Result<(), String> {
        if self.open {
            return Err("unclosed slide".into());
        }
        if self.page > 0 && self.at != paragraphs {
            return Err("content outside a slide".into());
        }
        Ok(())
    }
    /// The position of a forced break is a paragraph boundary, even
    /// when a zero-width label or the heading panel is between them.
    pub fn flowing(&mut self, i: usize, p: &mut Paragraph) -> bool {
        let Some(slide) = p.slide.as_ref() else {
            return false;
        };
        if self.source.contains(&slide.page) {
            return true;
        }
        let Some(request) = self.breaks.get_mut(&slide.page) else {
            return false;
        };
        let n = request.before.partition_point(|&start| start <= i);
        let forced = n > 0 && request.previous.is_some_and(|j| j < request.before[n - 1]);
        if p.frame_breaks(request.fraction, forced) {
            request.previous = Some(i);
        }
        true
    }
}

// Standard 10/11 pt Beamer size switches. The first run chooses the
// paragraph strut. Taller runs and formulae still require ink clearance.
pub(in super::super) fn beamer_pitch(pt: f32) -> Option<std::num::NonZeroU32> {
    std::num::NonZeroU32::new(match pt.round() as u32 {
        5 => 6000,
        6 => 7000,
        7 => 8000,
        8 => 9500,
        9 => 11000,
        10 => 12000,
        11 => 13600,
        12 => 14000,
        14 => 18000,
        17 => 22000,
        21 => 25000,
        25 => 30000,
        _ => return None,
    })
}
