use super::{Align, Drawing, Label, Part};

fn read(spec: &str, limit: usize) -> Result<Drawing<Label<'_>>, String> {
    Drawing::read(spec, limit, |item, _| {
        let cost = item.text.chars().count();
        Ok((item, cost))
    })
}

const OUTLINE: &str = "100 80\tP 2 0 97 112 -1 -1 -1 0 0 ";

#[test]
fn drawing_keeps_record_order_subpaths_and_fractional_rounding() {
    let spec = concat!(
        "100.6 80.0\tP 0 0 0 0 220 240 230 0 0 M 0 10 L 40 0 L 90 80 Z",
        "\tT 5.7 40 12.2 0 0 0 start   図 1  ",
        "\tP 1.6 0 97 112 -1 -1 -1 4.6 2 M 1 2 L 8.5 5 M 9 8 L 100 79"
    );
    let d = read(spec, 12).unwrap();
    assert_eq!([d.w, d.h], [101, 80]);
    let [Part::Path(a), Part::Label(label), Part::Path(b)] = d.parts.as_slice() else {
        panic!("unexpected paint order")
    };
    assert_eq!(a.fill, Some([220, 240, 230]));
    assert_eq!(a.width, 0);
    assert_eq!(label.at, [6, 40]);
    assert_eq!(label.size, 12);
    assert!(matches!(label.align, Align::Start));
    assert_eq!(label.text, "  図 1  ");
    assert_eq!(b.width, 2);
    assert_eq!(b.dash, Some([5, 2]));
    assert_eq!(b.to_string(), "M1 2L9 5M9 8L100 79");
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
        "0.1 0 0 0 5 5 5 0 0",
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
        "10 20\t",
        "10 20\tT 2 3 5 3 4 5 invalid hi",
        "10 20\tT 22 3 5 3 4 5 end hi",
        "10 20\tT 1 3 5 3 4 5 end ",
        "10 20\tT 1 3 0 3 4 5 end hi",
        "10 20\tT 1 3 3 3 4 5 start hi\n",
    ] {
        assert!(read(spec, 50).is_err(), "{spec}");
    }
}
