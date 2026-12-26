use super::{Item, Picture, Segment};

#[test]
fn records_preserve_geometry_paint_order_and_label_spaces() {
    let pic = Picture::parse(
        100.,
        80.,
        concat!(
            "P 0 0 0 0 255 207 67 0 0 M 0 0 L 15 0 C 10.5 1 3 4 -1 2 Z",
            "\tT 5.5 40 14 0 0 0 center   図 1  ",
            "\tP 1 0 97 112 -1 -1 -1 4 2 M 1 2 L 8.5 5 M 9 8 L 99 79"
        ),
    )
    .unwrap();
    let [
        Item::Path { fill, segments, .. },
        Item::Text { text, align, .. },
        Item::Path { ink, dash, .. },
    ] = pic.items.as_slice()
    else {
        panic!("unexpected paint order");
    };
    assert_eq!(*fill, Some(0xffcf43));
    assert_eq!(segments[2], Segment::Cubic([10.5, 1.], [3., 4.], [-1., 2.]));
    assert_eq!(segments[3], Segment::Close);
    assert_eq!(text, "  図 1  ");
    assert_eq!(*align, 0.5);
    assert_eq!(*ink, 0x006170);
    assert_eq!(*dash, Some([4., 2.]));
}

#[test]
fn overlay_opacity_follows_the_base_drawing() {
    let text = "T 0 0 12 14 15 16 start Ready";
    let pic = Picture::parse(100., 80., &format!("{text}\tA 0.625\t{text}")).unwrap();
    assert!(matches!(
        pic.items.as_slice(),
        [Item::Text { .. }, Item::Opacity(0.625), Item::Text { .. }]
    ));
}

#[test]
fn rejects_malformed_commands_before_painting_any_part_of_a_frame() {
    let ok = "T 0 0 12 14 15 16 start Ready";
    for n in [0., -1., f32::NAN, f32::INFINITY] {
        assert!(Picture::parse(n, 80., ok).is_err());
        assert!(Picture::parse(100., n, ok).is_err());
    }
    for bad in [
        "",
        "A -0.01",
        "A 1.01",
        "A NaN",
        "A 0.6 junk",
        "T 0 0 NaN 14 15 16 end x",
        "T 0 0 10 14 15 16 end a\nb",
        "T 0 0 10 14 15 16 bad x",
        "P 1 0 0 256 -1 -1 -1 0 0 M 0 0 L 5 5",
        "P 1 0 0 0 -1 -1 -1 0 0 M 0 0 L inf 5",
        "P 1 0 0 0 -1 -1 -1 0 0 M 2 3 C 1 4",
        "P 1 0 0 0 -1 -1 -1 0 0 M 0 0 Z",
        "P 1 0 0 0 -1 -1 -1 0 0 L 0 0",
        "P 1 0 0 0 -1 -1 -1 1e-30 1e-30 M 0 0 L 1 1",
    ] {
        assert!(
            Picture::parse(100., 80., &format!("{ok}\t{bad}")).is_err(),
            "{bad}"
        );
    }
}
