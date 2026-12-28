//! Optional space on an explicit line break. Keep the author's TeX
//! unit for export. Resolve relative lengths with the local type size.

use super::{FontPoints, article::Article};

const PT: f64 = 72. / 72.27;

fn length(data: &str) -> Option<(f64, &str)> {
    let (number, unit) = data.split_once(' ')?;
    let n = number.parse::<f64>().ok()?;
    (n.abs() <= 10_000. && matches!(unit, "pt" | "bp" | "cm" | "mm" | "in" | "ex" | "em"))
        .then_some((n, unit))
}

pub(in super::super) fn millipoints(
    spec: &str,
    ams: bool,
    points: Option<FontPoints>,
) -> Option<i32> {
    let (size, data) = spec.split_once(' ')?;
    let design = size.parse::<u32>().ok()?;
    if !(1..=512).contains(&design) {
        return None;
    }
    // In a first-page note cmr8's quad is 8.5 pt. Its x-height
    // is a fraction of the nominal 8 pt, not of that quad.
    let (em, quad) = if let Some(p) = points {
        let em = f64::from(p.size) * PT;
        (em, em)
    } else if ams {
        (
            f64::from(Article::physical_size(design as f32)),
            f64::from(Article::roman_quad(design)),
        )
    } else {
        let em = f64::from(design) * PT;
        (em, em)
    };
    let (n, unit) = length(data)?;
    let scale = match unit {
        "pt" => PT,
        "bp" => 1.,
        "cm" => 72. / 2.54,
        "mm" => 72. / 25.4,
        "in" => 72.,
        "em" => quad,
        // Computer Modern Roman's x-height.
        "ex" => em * (31. / 72.),
        _ => return None,
    };
    let value = (n * scale * 1000.).round();
    (value.abs() <= 14_400_000.).then_some(value as i32)
}

pub(in super::super) fn latex(data: &str) -> Option<String> {
    let (n, unit) = length(data)?;
    Some(format!("\\\\[{n}{unit}]\n"))
}

#[test]
fn keep_the_unit_and_resolve_the_local_height() {
    let gap = |spec: &str| millipoints(spec, true, None);
    assert_eq!(gap("8 0.4 ex"), Some(1373));
    assert_eq!(gap("8 1 em"), Some(8468));
    assert_eq!(gap("10 0.4 ex"), Some(1716));
    assert_eq!(gap("10 -2 pt"), Some(-1993));
    assert_eq!(
        millipoints(
            "12 1 em",
            true,
            Some(FontPoints {
                size: 11.5,
                leading: 0.
            })
        ),
        Some(11457)
    );
    assert_eq!(latex("0.4 ex").as_deref(), Some("\\\\[0.4ex]\n"));
    for value in ["nan pt", "1 mm\\foo", "2 pt]", "1 -", "inf em"] {
        assert!(latex(value).is_none());
        assert!(gap(&format!("8 {value}")).is_none());
    }
}
