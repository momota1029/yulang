//! Knuth–Plass line costs for justified Japanese paragraphs. Keep the
//! preceding line's fitness until the next break has been selected.
use super::Choice;

const NORMAL: usize = 1;
const CLASSES: usize = 4;

pub(super) use super::super::super::tex_cost::badness;

pub(super) fn fitness(ratio: f64, badness: f64) -> usize {
    if badness <= 12. {
        NORMAL
    } else if ratio < 0. {
        0 // tight
    } else if badness <= 99. {
        2 // loose
    } else {
        3 // very loose
    }
}

#[derive(Clone, Copy)]
struct Link {
    cost: f64,
    ratio: f64,
    start: usize,
    columns: u32,
    previous: u8,
}

pub(super) struct Paths(Vec<[Link; CLASSES]>);

impl Paths {
    pub(super) fn new(boundaries: usize) -> Self {
        let empty = Link {
            cost: f64::INFINITY,
            ratio: 0.,
            start: 0,
            columns: 0,
            previous: 0,
        };
        let mut paths = vec![[empty; CLASSES]; boundaries];
        paths[0][NORMAL].cost = 0.;
        Self(paths)
    }

    // The four predecessor costs depend only on the start. All possible
    // line endings from here can share them.
    pub(super) fn parents(&self, start: usize, adjacent: i32) -> [(f64, usize); CLASSES] {
        std::array::from_fn(|fit| {
            let mut best = (f64::INFINITY, NORMAL);
            for (k, link) in self.0[start].iter().enumerate() {
                let cost = link.cost
                    + if k.abs_diff(fit) > 1 {
                        f64::from(adjacent)
                    } else {
                        0.
                    };
                if cost <= best.0 {
                    best = (cost, k);
                }
            }
            best
        })
    }

    pub(super) fn consider(&mut self, start: usize, fit: usize, previous: usize, line: Choice) {
        let link = &mut self.0[line.next][fit];
        // TeX retains the later predecessor on equal cumulative demerits.
        if line.cost <= link.cost {
            *link = Link {
                cost: line.cost,
                start,
                ratio: line.ratio,
                columns: line.columns,
                previous: previous as u8,
            };
        }
    }

    pub(super) fn finish(self, choices: &mut [Choice]) -> Option<()> {
        let mut end = self.0.len() - 1;
        let mut fit =
            (0..CLASSES).min_by(|&a, &b| self.0[end][a].cost.total_cmp(&self.0[end][b].cost))?;
        while end > 0 {
            let link = self.0[end][fit];
            if !link.cost.is_finite() || link.start >= end {
                return None;
            }
            choices[link.start] = Choice {
                cost: link.cost,
                next: end,
                ratio: link.ratio,
                columns: link.columns,
            };
            end = link.start;
            fit = usize::from(link.previous);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ams(text: &str, room: u32, title: bool) -> (Vec<usize>, Vec<u64>) {
        use super::super::{Alignment, Glyphs, KrillaGlyph, Paragraph, layout, typeset};
        use crate::typeset::pdf::mixed::English;
        use krilla::text::GlyphId;
        let mut p = Paragraph::default();
        p.article_metrics(None, title);
        p.block.align = if title {
            Alignment::Center
        } else {
            Alignment::Justify
        };
        p.english = Some(English { hyphenation: None }.into());
        p.styled_text(text, 2, None);
        let mut g = Glyphs::default();
        let pieces = typeset::measure(text, 0, 10000, 50, true, &mut |_, start, s| {
            for i in start..start + s.len() {
                g.items.push(KrillaGlyph::new(
                    GlyphId::new(1),
                    1.,
                    0.,
                    0.,
                    0.,
                    i..i + 1,
                    None,
                ));
                g.ends.push(100 * (i + 1) as u64);
            }
            Ok::<_, typeset::Error>(typeset::Advance::plain(s.len() * 100))
        })
        .unwrap();
        let rows = layout(
            &p,
            &[],
            &mut g,
            &vec![0; text.len()],
            &mut [],
            &mut vec![],
            |_| 100.,
            &pieces,
            room,
            room,
            1.,
            0.,
            Default::default(),
            Default::default(),
            &mut Vec::new(),
        )
        .unwrap();
        (rows.lines.iter().map(|l| l.visible_end).collect(), g.ends)
    }

    #[test]
    fn ams_centering_prefers_the_last_word_that_fits_but_penalizes_hyphens() {
        assert_eq!(ams("AA BB CC DD", 800, true).0, [8, 11]);
        assert_eq!(ams("AA BB C-DD", 800, true).0, [5, 10]);
        assert_eq!(ams("AA BB CC DD", 790, true).0, [5, 11]);
    }

    #[test]
    fn ams_justification_uses_the_sentence_space_factor() {
        // The sentence space has three times the normal stretch. At
        // 40 units of slack the two spaces therefore take 30 and 10.
        let (breaks, ends) = ams("a. b c ddd", 640, false);
        assert_eq!(breaks, [6, 10]);
        assert_eq!((ends[2] - ends[1], ends[4] - ends[3]), (130, 110));
    }

    #[test]
    fn tex_badness_changes_the_winning_line_count() {
        // Two viable endings of a paragraph with inline mathematics.
        let score = |r| (10. + badness(r)).powi(2);
        let short = score(0.01214) + score(-0.62997) + score(0.);
        let long = score(0.48634) + score(0.56733) + score(0.11736) + score(0.);
        assert_eq!(short, 1425.);
        assert_eq!(long, short);
        let mut paths = Paths::new(4);
        let line = |cost, next| Choice {
            cost,
            next,
            ratio: 0.,
            columns: 100,
        };
        paths.consider(0, NORMAL, NORMAL, line(1325., 1));
        paths.consider(0, NORMAL, NORMAL, line(1325., 2));
        paths.consider(1, NORMAL, NORMAL, line(short, 3));
        paths.consider(2, NORMAL, NORMAL, line(long, 3));
        let mut choices = [line(0., 0); 4];
        paths.finish(&mut choices).unwrap();
        assert_eq!((choices[0].next, choices[2].next), (2, 3));
    }

    #[test]
    fn a_cheaper_tight_line_can_lose_before_a_loose_one() {
        let mut paths = Paths::new(2);
        for (ratio, cost) in [(-0.6, 200.), (0., 300.)] {
            let fit = fitness(ratio, badness(ratio));
            paths.consider(
                0,
                fit,
                NORMAL,
                Choice {
                    cost,
                    next: 1,
                    ratio,
                    columns: 50,
                },
            );
        }
        let loose = fitness(0.6, badness(0.6));
        assert_eq!(paths.parents(1, 10_000)[NORMAL], (200., 0));
        assert_eq!(paths.parents(1, 10_000)[loose], (300., NORMAL));
        assert_eq!(paths.parents(1, 0)[loose], (200., 0));
        assert_eq!(paths.parents(1, -100)[loose], (100., 0));
    }
}
