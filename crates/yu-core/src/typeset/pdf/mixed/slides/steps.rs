//! Check page expansion against a target that records all visible operations.
use super::super::{
    Book, BookTarget, BookTrace, Deferred, Error, KrillaGlyph, Labels, Object, Page, PageSlot,
    Panel, Paragraph, Point, Rect, Settings, Slide, layout_book_deferred, slide_pages,
};
use crate::typeset::deferred::{Answer, Ask, Evaluate, Query};

fn paragraph((page, step): (usize, usize)) -> Paragraph {
    Paragraph {
        slide: Some(Box::new(Slide {
            page,
            step,
            panel: None,
            title: false,
        })),
        ..Paragraph::default()
    }
}

#[test]
fn fractional_slide_keeps_the_same_frame_and_follows_small_print_pitch() {
    let mut book = Book::symmetric(Settings {
        width: 453.5433,
        height: 255.1181,
        margin_x: 28.,
        margin_y: 10.,
        leading: 13.6,
        size: 11.,
        ..Settings::default()
    });
    book.outside = 28.5433;
    book.bottom = 10.1181;
    book.frame = Some(super::super::book::TextFrame {
        width: 397,
        height: 235,
        ascent: 880,
        trim_open: true,
    });
    book.validate().unwrap();
    let mut deck = [(0, 0), (1, 0), (1, 0)].map(paragraph);
    deck[2].slide.as_mut().unwrap().panel = Some(Panel {
        id: 0,
        x: 400,
        y: 10,
        width: 53,
        height: 210,
        wrap: true,
    });
    let mut flow = super::Flow::new(&deck, &book, 2.).unwrap().unwrap();
    let mut body = flow.begin(
        *deck[0].slide.as_deref().unwrap(),
        1.,
        0,
        std::num::NonZeroU32::new(9500),
        None,
    );
    let a = body.put(7040, 960, true, None, 397).unwrap();
    let b = body.put(7040, 960, false, None, 397).unwrap();
    let c = body.put(14000, 960, false, None, 397).unwrap();
    assert_eq!(a.left, 28.);
    assert_eq!(b.baseline - a.baseline, 9500);
    assert_eq!(c.baseline - b.baseline, 960 + 1000 + 14000);
    let next = flow.begin(*deck[1].slide.as_deref().unwrap(), 1., 0, None, None);
    let band = next.band(a.baseline, 7040, 960, 10).unwrap();
    assert_eq!((band.left, band.units), (28., 372));
    deck[2]
        .slide
        .as_mut()
        .unwrap()
        .panel
        .as_mut()
        .unwrap()
        .width += 1;
    assert!(super::Flow::new(&deck, &book, 2.).is_err());
}

#[test]
fn untitled_measured_frame_keeps_its_glue_and_fractional_measure() {
    let mut book = Book::symmetric(Settings {
        width: 453.,
        height: 255.,
        margin_x: 10.,
        margin_y: 10.,
        leading: 13.6,
        size: 11.,
        ..Settings::default()
    });
    book.style = super::PageStyle::Beamer;
    let mut p = paragraph((0, 0));
    let spec = "ptex-ja 11000 12000 909 0 left flow width 431725 0 229339 c 1 2 7970 m cover s 0 0 0 0 0 0 0 0 14";
    p.slide_format(spec, Default::default(), false).unwrap();
    assert!((p.slide_width_correction(433, 1.) + 1.275).abs() < 0.0001);
    assert_eq!(p.slide_width_correction(395, 1.), 0.);
    let deck = [p, paragraph((1, 0))];
    let flow = super::Flow::new(&deck, &book, 2.).unwrap().unwrap();
    assert!(!flow.frames[0].center);
    assert!(flow.frames[1].center);
}

#[test]
fn projected_beamer_markers_use_the_label_glue_and_keep_the_body_at_normal_size() {
    use super::super::{Flex, Glue, SlideFonts};
    let spec =
        "ja 8000 9500 0 0 left flow 0 240000 c 0 0 0 l s 0 1 2989 2989 2989 2491 2989 2491 8";
    let build_for = |prefix: &str, text: &str, kind: &str| {
        let mut p = paragraph((0, 0));
        let fixed = Flex {
            order: 0,
            weight: 1,
            limit: Some(0),
        };
        p.text(text);
        p.glue(
            Glue {
                width: 500,
                stretch: fixed,
                shrink: fixed,
                keep: false,
            },
            None,
        );
        p.text("Body");
        let fonts = SlideFonts {
            math_bullet: Some((30, [0.73, 0.64, 0.59, 0.53125, 0.514, 0.5, 0.5])),
            ..Default::default()
        };
        p.slide_format(&format!("{prefix}{spec} {kind}"), fonts, false)?;
        Ok::<_, String>(p)
    };
    const PT: f32 = 72. / 72.27;
    let build = |text: &str, kind: &str| build_for("", text, kind);
    // At 8 pt CMSS8 has an 8.5 pt quad, while the OpenType Latin
    // Modern Sans used with luatexja-fontspec has an 8 pt quad.
    for (prefix, em) in [("ptex-", 8.5), ("mincho-", 8.), ("medium-", 8.)] {
        let p = build_for(prefix, "10", "number-ball").unwrap();
        assert!((p.composition.side.unwrap() - 2. * em * PT).abs() < 0.001);
    }
    for (label, tag, digit) in [("10", "number-ball-gray", true), ("•", "item-ball", false)] {
        let p = build(label, tag).unwrap();
        let size = p.runs[0].size.unwrap();
        assert!((size - 5. * PT).abs() < 0.001);
        assert!((p.runs[2].size.unwrap() - 8. * PT).abs() < 0.001);
        assert!((p.composition.side.unwrap() - 2. * 8.5 * PT).abs() < 0.001);
        let ball = p.slide_ball(0, 14., 20., 100., size).unwrap();
        assert_eq!(ball.center.x, 17.);
        assert_eq!(ball.digit.is_some(), digit);
        assert!(
            p.slide_ball(p.runs[2].start, 25., 50., 100., size)
                .is_none()
        );
    }
    for (label, kind) in [("(*)", "item-label"), ("•", "")] {
        let p = build(label, kind).unwrap();
        assert!(p.slide_ball(0, 14., 20., 100., 8. * PT).is_none());
        if kind.is_empty() {
            assert_eq!(p.runs[0].face, 30);
            assert_eq!(p.slide_format.unwrap().symbol_advance, Some(0.53125));
        }
    }
    assert!(build("Body", "item-ball").is_err());
    assert!(build("•", "number-ball").is_err());
}

#[test]
fn continuations_count_as_frames_but_overlay_steps_do_not() {
    let book = Book::symmetric(Settings {
        width: 453.,
        height: 255.,
        margin_x: 10.,
        margin_y: 10.,
        leading: 13.6,
        size: 11.,
        ..Settings::default()
    });
    let mut deck = [(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)].map(paragraph);
    for (i, p) in deck.iter_mut().enumerate() {
        p.frame_counter(i == 3, false, Default::default());
    }
    let p = &mut deck[2];
    assert!(!p.frame_breaks(0.95, false));
    p.slide_format(
        "ja 11000 12000 0 0 left flow 0 240000 c 0 0 0 l",
        Default::default(),
        false,
    )
    .unwrap();
    for v in [0., 1.1, f32::NAN] {
        assert!(!p.frame_breaks(v, false));
    }
    assert!(p.frame_breaks(0.95, false));
    p.slide_breaks.as_mut().unwrap().lines = vec![(0, 20000), (1, 20000), (2, 20000)];
    let flow = super::Flow::new(&deck, &book, 2.).unwrap().unwrap();
    assert_eq!(flow.pages, [0..2, 2..5, 5..6, 6..7]);
    assert_eq!(
        flow.frames
            .iter()
            .map(|f| (f.number, f.total))
            .collect::<Vec<_>>(),
        [(1, 4), (2, 4), (1, 2), (2, 2)]
    );
    let mut overlay = paragraph((1, 1));
    overlay.frame_counter(false, false, Default::default());
    assert!(super::Flow::new(&[deck[0].clone(), deck[2].clone(), overlay], &book, 2.).is_err());
}

#[test]
fn steps_are_contiguous_and_reset_at_each_slide() {
    let deck = [(0, 0), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1)].map(paragraph);
    assert_eq!(slide_pages(&deck), [0..3, 3..4, 4..6]);
    assert!(slide_pages(&[Paragraph::default()]).is_empty());
    for steps in [
        [(0, 0), (0, 2), (1, 0)],
        [(0, 0), (0, 1), (0, 0)],
        [(0, 0), (1, 1), (2, 0)],
        [(0, 0), (1, 0), (usize::MAX, 0)],
    ] {
        let deck = steps.map(paragraph);
        assert!(slide_pages(&deck).is_empty());
        let book = Book::symmetric(Settings {
            width: 720.,
            ..Settings::default()
        });
        assert!(
            matches!(super::Flow::new(&deck, &book, 2.), Err(Error::Furniture(message)) if message.contains("order"))
        );
    }
}

#[test]
#[ignore = "set YUMARK_FONTS to the directory containing HaranoAjiMincho-Regular.otf"]
fn each_step_replays_the_same_layout_with_physical_links_and_logical_numbers() {
    let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    let data = [std::fs::read(dir.join("HaranoAjiMincho-Regular.otf"))
        .unwrap()
        .into()];
    let mut book = Book::symmetric(Settings {
        width: 720.,
        height: 405.,
        margin_x: 32.,
        margin_y: 32.,
        leading: 25.,
        size: 18.,
        japanese: true,
        folios: true,
        ..Settings::default()
    });
    // Use the slide class's fixed ascender and leave two lines for the folio.
    book.bottom = 50.;
    book.frame = Some(super::super::book::TextFrame {
        width: 656,
        height: 323,
        ascent: 880,
        trim_open: true,
    });
    let mut deck = [(0, 0), (0, 1), (1, 0), (1, 1)].map(paragraph);
    deck[0].reference("図", 0, None, 3);
    assert_eq!(deck[0].plain_text(), "図");
    deck[1].slide.as_mut().unwrap().panel = Some(Panel {
        id: 0,
        x: 32,
        y: 32,
        width: 200,
        height: 100,
        wrap: true,
    });
    deck[1].object(Object {
        id: 7,
        width: 1000,
        up: 1000,
        down: 0,
    });
    deck[2].deferred_text(0, "8", "step".into(), 0, None);
    deck[3].page_reference(
        PageSlot {
            target: 1,
            sample: "8".into(),
            trailing: false,
            description: "panel".into(),
        },
        0,
        None,
    );
    let mut positions = vec![];
    let pages = layout_book_deferred(
        &deck,
        &data,
        &book,
        2.,
        100,
        Output::default(),
        BookTrace {
            placements: Some(&mut |p| positions.push((p.page, p.paragraph, p.left, p.top))),
            phase: &mut |_| {},
        },
        None,
        Some(Deferred {
            evaluator: &Numbers,
            labels: &Numbers,
        }),
    )
    .unwrap();
    assert_eq!(pages.len(), 4);
    assert_eq!(pages[0].text, "図1");
    assert_eq!(pages[1].text, "図1");
    assert_eq!(pages[2].text, "後2");
    assert_eq!(pages[3].text, "後12");
    assert_eq!(pages[0].links, [3]);
    assert_eq!(pages[1].links, [3]);
    assert!(pages[2].links.is_empty());
    assert_eq!(pages[3].links, [1]);
    assert!(pages[0].objects.is_empty());
    assert_eq!(pages[1].objects, [7]);
    assert_eq!(
        positions
            .iter()
            .map(|&(page, p, _, _)| (page, p))
            .collect::<Vec<_>>(),
        [(0, 0), (1, 0), (1, 1), (2, 2), (3, 2), (3, 3)]
    );
    // The placed object already excludes 200 pt while it is still hidden.
    assert_eq!(positions[0].2, 232.);
    assert_eq!(
        (positions[0].2, positions[0].3),
        (positions[1].2, positions[1].3)
    );
}

struct Numbers;
impl Labels for Numbers {
    fn lookup_label(&self, _: &str) -> Result<(&str, usize), String> {
        Ok(("panel", 1))
    }
}
impl Evaluate for Numbers {
    fn evaluate(&self, _: usize, ask: &mut Ask<'_>) -> Result<String, String> {
        assert_eq!(ask(Query::Here, "")?, Answer::Number(2));
        assert_eq!(ask(Query::Pages, "")?, Answer::Number(2));
        assert_eq!(ask(Query::Page, "panel")?, Answer::Number(1));
        Ok("後".into())
    }
}

#[derive(Default)]
struct Output(Vec<Sheet>);
impl BookTarget for Output {
    type Output = Vec<Sheet>;
    fn page(
        &mut self,
        index: usize,
        _: &Settings,
        paint: impl FnOnce(&mut dyn Page) -> Result<(), Error>,
    ) -> Result<(), Error> {
        assert_eq!(index, self.0.len());
        let mut sheet = Sheet::default();
        paint(&mut sheet)?;
        self.0.push(sheet);
        Ok(())
    }
    fn finish(self) -> Result<Self::Output, Error> {
        Ok(self.0)
    }
}

#[derive(Default)]
struct Sheet {
    text: String,
    objects: Vec<usize>,
    links: Vec<usize>,
}
impl Page for Sheet {
    fn text(&mut self, _: Point, _: &[KrillaGlyph], _: usize, text: &str, _: f32, _: [u8; 3]) {
        self.text.push_str(text);
    }
    fn object(&mut self, id: usize, _: f32, _: f32, _: f32, _: [u8; 3]) {
        self.objects.push(id);
    }
    fn link(&mut self, _: Rect, page: usize, _: Point) {
        self.links.push(page);
    }
    fn rule(&mut self, _: f32, _: f32, _: f32, _: f32, _: [u8; 3]) -> Result<(), Error> {
        Ok(())
    }
}

#[test]
fn theme_columns_use_the_current_sheet_and_reject_out_of_bounds_panels() {
    let style = |page, spec: &str| {
        let mut p = paragraph((0, 0));
        p.slide_format_on(spec, Default::default(), true, page)?;
        Ok::<_, String>(p)
    };
    let narrow = (362.83466, 272.12598);
    let wide = (498.89764, 280.62991);
    let spec =
        "ipa 11000 12000 512 0 left flow width 311811 55126 253614 c 0 0 0 l 1 T 11 200000 129999";
    let p = style(narrow, spec).unwrap();
    let col = p.slide.unwrap().panel.unwrap();
    assert_eq!((col.x, col.width, col.height), (200, 130, 272));
    assert_eq!(p.slide_format.unwrap().measure(), Some(129999));
    let moved = spec.replace("200000", "355000");
    assert!(style(narrow, &moved).is_err());
    assert_eq!(
        style(wide, &moved)
            .unwrap()
            .slide
            .unwrap()
            .panel
            .unwrap()
            .height,
        280
    );
    for bad in ["0", "362860", "invalid"] {
        assert!(style(narrow, &spec.replace("311811", bad)).is_err());
    }
    // A manuscript written before the measure field still opens.
    assert!(style(narrow, &spec.replace("width 311811 ", "")).is_ok());
}
