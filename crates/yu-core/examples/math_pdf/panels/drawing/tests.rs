use super::{Align, Drawing, Label, Part};

fn read(spec: &str, limit: usize) -> Result<Drawing<Label<'_>>, String> {
    Drawing::read(spec, limit, |item, _| {
        let cost = item.text.chars().count();
        Ok((item, cost))
    })
}

const OUTLINE: &str = "100 80\tP 2 0 97 112 -1 -1 -1 0 0 ";

#[test]
fn drawing_keeps_record_order_subpaths_and_fractional_geometry() {
    let spec = concat!(
        "100.6 80.125\tP 0 0 0 0 220 240 230 0 0 M 0 10 L 40 0 L 90 80 Z",
        "\tT 5.7 40 12.2 0 0 0 start   図 1  ",
        "\tP 1.6 0 97 112 -1 -1 -1 4.6 2.35 M 1 2 L 8.5 5 M 9 8 L 99.75 79"
    );
    let d = read(spec, 12).unwrap();
    assert_eq!([d.w, d.h], [100.6, 80.125]);
    let [Part::Path(a), Part::Label(label), Part::Path(b)] = d.parts.as_slice() else {
        panic!("unexpected paint order")
    };
    assert_eq!(a.fill, Some([220, 240, 230]));
    assert_eq!(a.width, 0.);
    assert_eq!(label.at, [5.7, 40.]);
    assert_eq!(label.size, 12.2);
    assert!(matches!(label.align, Align::Start));
    assert_eq!(label.text, "  図 1  ");
    assert_eq!(b.width, 1.6);
    assert_eq!(b.dash, Some([4.6, 2.35]));
    assert_eq!(b.to_string(), "M1 2L8.5 5M9 8L99.75 79");
    assert!(read(&spec.replace("99.75", "99.81"), 12).is_err());
    assert_eq!(d.cost, 12);
    assert!(read(spec, 11).is_err());
}

#[test]
fn drawing_envelope_checks_cubic_extrema_with_half_the_stroke() {
    // y reaches 1 at t = 1/2. Controls can be outside a box.
    let at_edge = format!("{OUTLINE}M 1 40 C 10 -12 90 -12 99 40");
    assert!(read(&at_edge, 1).is_ok());
    assert!(read(&at_edge.replace("-12", "-13"), 1).is_err());
    // This cubic has two stationary points.
    let both = format!("{OUTLINE}M 5 40 C 30 -80 70 160 95 40");
    assert!(read(&both, 1).is_ok());
    assert!(read(&both.replace("-80", "-150"), 1).is_err());
    assert!(read(&both.replace("160", "180"), 1).is_err());
    assert!(read(&format!("{OUTLINE}M 0 40 L 100 40"), 1).is_err());
}

#[test]
fn drawing_rejects_malformed_paths_numbers_and_labels() {
    for tail in [
        "",
        "M 1 1",
        "M 2 3 M 2 1 L 3 8",
        "M 9 9 L 9 9",
        "M 2 3 Z",
        "L 2 3",
        "M 2 3 C 4 5",
        "M 2 3 L 5 6 Z L 4 4",
        "M 2 3 Q 2 3 8 9",
        "M 3 3 L -inf 7",
        "M 2 2 L NaN 70",
        "M 2 2 L 1e45 70",
    ] {
        assert!(read(&format!("{OUTLINE}{tail}"), 50).is_err(), "{tail}");
    }
    for header in [
        "inf 0 0 0 5 5 5 0 0",
        "0.1 0 0 0 5 5 5 -0.1 1",
        "-0.1 0 0 0 5 5 5 0 0",
        "0 0 0 0 -1 -1 -1 0 0",
        "2 256 0 0 -1 -1 -1 0 0",
        "2 0 1 0 -1 5 -1 0 0",
        "2 0 0 0 0 0 0 0 1",
    ] {
        assert!(
            read(&format!("10 20\tP {header} M 2 3 L 5 9"), 5).is_err(),
            "{header}"
        );
    }
    for spec in [
        "10 20",
        "1e9999 10\tT 1 1 1 1 2 3 end bad",
        "-0.001 10\tT 1 1 1 1 2 3 end bad",
        "10 20\t",
        "10 20\tT 2 3 5 3 4 5 invalid hi",
        "10 20\tT 22 3 5 3 4 5 end hi",
        "10 20\tT 1 3 5 3 4 5 end ",
        "10 20\tT 1 3 0 3 4 5 end hi",
        "10 20\tT 1 3 NaN 3 4 5 end hi",
        "10 20\tT 10.001 3 1 3 4 5 end hi",
        "10 20\tT 1 3 3 3 4 5 start hi\n",
    ] {
        assert!(read(spec, 50).is_err(), "{spec}");
    }
}

#[test]
fn drawing_hairlines_and_tiny_transform_residuals_have_compact_geometry() {
    let edge = "1.2 1.2\tP 0.2 0 0 0 -1 -1 -1 0 0 M 0.1 0.1 L 1.1 1.1";
    assert!(read(edge, 1).is_ok());
    let spec = "1 1\tP 0.1 0 0 0 -1 -1 -1 0.25 0.15 M 0.05 0.05 L 0.95 0.95";
    let d = read(spec, 1).unwrap();
    let Part::Path(path) = &d.parts[0] else {
        panic!()
    };
    assert_eq!(path.width, 0.1);
    assert_eq!(path.dash, Some([0.25, 0.15]));
    assert!(read(&spec.replace("0.05", "0.049"), 1).is_err());
    let d = read("1 1\tP 0 0 0 0 50 50 50 0 0 M 1e-220 0 L 0 1 L 1 0 Z", 3).unwrap();
    let Part::Path(path) = &d.parts[0] else {
        panic!()
    };
    assert_eq!(path.to_string(), "M1e-220 0L0 1L1 0Z");
}

#[test]
fn vector_qr_preserves_payload_and_quiet_zone() {
    use super::Segment;
    let result = read("6400 2900\tQ 3500 A B", 2000).unwrap();
    let [Part::Path(path)] = result.parts.as_slice() else {
        panic!()
    };
    assert_eq!(path.fill, Some([0; 3]));
    assert_eq!(result.cost * 5, path.segments.len() * 4);
    let Segment::Move(start) = path.segments[0] else {
        panic!()
    };
    assert_eq!(start, [3900., 400.]);
    let Segment::Line(end) = path.segments[1] else {
        panic!()
    };
    assert_eq!(end, [4600., 400.]);
    let padded = read("4100 4100\tQp 1000 0 A B", 2000).unwrap();
    let [Part::Path(p)] = padded.parts.as_slice() else {
        panic!()
    };
    assert!(matches!(p.segments[0], Segment::Move([1000., 1000.])));
    assert!(matches!(p.segments[1], Segment::Line([1700., 1000.])));
    assert!(read("6400 2900\tQ 3500 A B", result.cost - 1).is_err());
    for spec in [
        "20 21\tQ 0 A",
        "21 21\tQ 1 A",
        "21 21\tQ 0 ",
        "21 21\tQ 0 A\nB",
        "21 21\tQp 11 0 A",
    ] {
        assert!(read(spec, 2000).is_err(), "{spec}");
    }
}
