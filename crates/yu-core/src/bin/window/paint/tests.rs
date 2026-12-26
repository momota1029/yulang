use super::{Item, Picture, Segment};
fn parse(w: f32, h: f32, contents: &str) -> Result<Picture, String> {
    Picture::parse(w, h, contents, &super::Images::default())
}

#[test]
fn records_preserve_geometry_paint_order_and_label_spaces() {
    let pic = parse(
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
    let pic = parse(100., 80., &format!("{text}\tA 0.625\t{text}")).unwrap();
    assert!(matches!(
        pic.items.as_slice(),
        [Item::Text { .. }, Item::Opacity(0.625), Item::Text { .. }]
    ));
}

#[test]
fn rejects_malformed_commands_before_painting_any_part_of_a_frame() {
    let ok = "T 0 0 12 14 15 16 start Ready";
    for n in [0., -1., f32::NAN, f32::INFINITY] {
        assert!(parse(n, 80., ok).is_err());
        assert!(parse(100., n, ok).is_err());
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
        assert!(parse(100., 80., &format!("{ok}\t{bad}")).is_err(), "{bad}");
    }
}

#[test]
fn pictures_retain_registered_images_without_reopening_the_path() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test sprite.png");
    let name = path.to_str().unwrap();
    let mut assets = super::Images::default();
    assert!(assets.load(name).is_err());
    let file = std::fs::File::create(&path).unwrap();
    png::Encoder::new(file, 2, 1)
        .write_header()
        .unwrap()
        .write_image_data(&[1, 2])
        .unwrap();
    assert_eq!(assets.load(name).unwrap(), "1 2 1");
    std::fs::remove_file(path.as_path()).unwrap();
    assert_eq!(assets.load(name).unwrap(), "1 2 1");
    for bad in [
        "I 0 1 0 0 1 0 0",
        "I 2 1 0 0 1 0 0",
        "I test.png 1 0 0 1 0 0",
        "I 1 1 0 0 1 0",
        "I 1 1 0 0 1 NaN 0",
        "I 1 1 0 0 1 0 0 extra",
    ] {
        assert!(Picture::parse(32., 32., bad, &assets).is_err(), "{bad}");
    }
    let items = "I 1 1 0 0 1 10 20\tA 0.5\tI 1 0 2 -2 0 20 10";
    let pic = Picture::parse(32., 32., items, &assets).unwrap();
    drop(assets);
    let [
        Item::Sprite { image: a, .. },
        Item::Opacity(alpha),
        Item::Sprite {
            image: b,
            transform,
        },
    ] = pic.items.as_slice()
    else {
        panic!("unexpected paint order");
    };
    assert_eq!(*alpha, 0.5);
    assert_eq!(*transform, [0., 2., -2., 0., 20., 10.]);
    assert!(std::sync::Arc::ptr_eq(a, b));
}

#[test]
fn repeated_images_count_toward_the_expanded_frame_limit() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stripes.png");
    let stripes: Vec<u8> = (0..32768).map(|i| (i % 2) as u8).collect();
    png::Encoder::new(std::fs::File::create(&path).unwrap(), 1024, 32)
        .write_header()
        .unwrap()
        .write_image_data(&stripes)
        .unwrap();
    let mut images = super::Images::default();
    images.load(path.to_str().unwrap()).unwrap();
    let record = "I 1 1 0 0 1 20 20";
    assert!(Picture::parse(40., 40., &[record; 4].join("\t"), &images).is_ok());
    assert!(Picture::parse(40., 40., &[record; 5].join("\t"), &images).is_err());
    let row = "G 1 0 0 1 20 20 1024 1 1 1 1";
    assert!(Picture::parse(40., 40., row, &images).is_ok());
    assert!(Picture::parse(40., 40., &format!("{row} 1"), &images).is_err());
}

#[test]
fn tile_rows_advance_along_the_transformed_x_axis_and_skip_empty_cells() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("tiles.png");
    std::fs::write(
        &path,
        include_bytes!("../../../../../../examples/window/isles.png"),
    )
    .unwrap();
    let mut images = super::Images::default();
    let name = path.to_str().unwrap();
    assert_eq!(images.load(name).unwrap(), "1 64 48");
    let ids = images.sheet("1 16 16").unwrap();
    assert_eq!(ids, "2 3 4 5 6 7 8 9 10 11 12 13");
    let row = "G 0 2 -2 0 7 11 16 0 2 0 13";
    let pic = Picture::parse(100., 200., row, &images).unwrap();
    assert_eq!(pic.items.len(), 2);
    for (item, (id, y)) in pic.items.iter().zip([(2, 43.), (13, 107.)]) {
        let Item::Sprite { image, transform } = item else {
            panic!("expected a tile");
        };
        assert_eq!(*transform, [0., 2., -2., 0., 7., y]);
        assert!(std::sync::Arc::ptr_eq(image, &images.get(id).unwrap()));
    }
    for bad in [
        "G 1 0 0 1 1 1 16",
        "G 1 0 0 1 1 1 16 2 0 14",
        "G 1 0 0 1 1 1 16 2 bogus",
        "G 1 0 0 1 1 1 0 2",
        "G 1 0 0 1 1 1 NaN 2",
        "G 1e9 0 0 1 1 1 16 0 2",
    ] {
        assert!(Picture::parse(10., 10., bad, &images).is_err(), "{bad}");
    }
}
