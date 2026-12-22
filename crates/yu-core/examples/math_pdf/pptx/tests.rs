use super::*;
use roxmltree::Document;
use std::{
    collections::{BTreeMap, HashSet},
    io::{Cursor, Read},
};
use zip::ZipArchive;

#[test]
fn slides_are_native_editable_shapes_in_the_painted_order() {
    let (scene, _) = Scene::flow(
        concat!(
            "drawing 1000 1000",
            "\tP 0 0 0 0 0 97 112 0 0 M 0 0 L 1000 0 L 0 1000 Z",
            "\tP 10 32 16 8 -1 -1 -1 20 30 M 100 300 C 200 500 600 800 900 900"
        ),
        &[],
        10,
    )
    .unwrap();
    let texts = Texts::default();
    let mut deck = target(&scene, &texts, &[], &[], Images::new());
    deck.prepare(&[]).unwrap();
    let settings = Settings {
        width: 720.,
        height: 405.,
        ..Settings::default()
    };
    deck.page(0, &settings, |slide| {
        slide.object(0, 45., 50., 20., [0; 3]);
        Ok(())
    })
    .unwrap();
    deck.page(1, &settings, |slide| slide.rule(2., 4., 5., 1., [3, 7, 9]))
        .unwrap();

    let mut archive = ZipArchive::new(Cursor::new(deck.finish().unwrap())).unwrap();
    let mut parts = BTreeMap::new();
    for i in 0..archive.len() {
        let mut file = archive.by_index(i).unwrap();
        let mut xml = String::new();
        file.read_to_string(&mut xml).unwrap();
        Document::parse(&xml).unwrap();
        assert!(parts.insert(file.name().to_owned(), xml).is_none());
    }
    let root = Document::parse(&parts["ppt/presentation.xml"]).unwrap();
    let size = root
        .descendants()
        .find(|n| n.has_tag_name("sldSz"))
        .unwrap();
    assert_eq!(size.attribute("cx"), Some("9144000"));
    assert_eq!(size.attribute("cy"), Some("5143500"));
    assert_eq!(
        root.descendants()
            .filter(|n| n.has_tag_name("sldId"))
            .count(),
        2
    );
    let rels = &parts["ppt/_rels/presentation.xml.rels"];
    for i in 1..=2 {
        assert!(rels.contains(&format!("slides/slide{i}.xml")));
        assert!(parts[&format!("ppt/slides/_rels/slide{i}.xml.rels")].contains("slideLayout1.xml"));
    }

    let first = Document::parse(&parts["ppt/slides/slide1.xml"]).unwrap();
    let mut ids = HashSet::new();
    for node in first.descendants().filter(|n| n.has_tag_name("cNvPr")) {
        assert!(ids.insert(node.attribute("id").unwrap()));
    }
    let group = first
        .descendants()
        .find(|n| n.has_tag_name("grpSp"))
        .unwrap();
    let paths = group
        .children()
        .filter(|n| n.has_tag_name("sp"))
        .collect::<Vec<_>>();
    assert_eq!(paths.len(), 2);
    assert!(paths[0].descendants().any(|n| n.has_tag_name("close")));
    assert!(
        paths[0]
            .descendants()
            .any(|n| n.attribute("val") == Some("006170"))
    );
    assert!(paths[1].descendants().any(|n| n.has_tag_name("cubicBezTo")));
    let dash = paths[1]
        .descendants()
        .find(|n| n.has_tag_name("ds"))
        .unwrap();
    assert_eq!(dash.attribute("d"), Some("200000"));
    assert_eq!(dash.attribute("sp"), Some("300000"));
    assert!(parts["ppt/slides/slide2.xml"].contains("030709"));
    assert!(!parts["ppt/slides/slide2.xml"].contains("custGeom"));
}

#[test]
fn a_presentation_cannot_mix_slide_dimensions() {
    let scene = Scene::default();
    let texts = Texts::default();
    let mut deck = target(&scene, &texts, &[], &[], Images::new());
    let mut size = Settings::default();
    deck.page(0, &size, |_| Ok(())).unwrap();
    size.width += 1.;
    assert!(matches!(
        deck.page(1, &size, |_| Ok(())),
        Err(Error::Geometry)
    ));
}

#[test]
fn pdf_attachments_use_one_embedded_preview_across_slide_steps() {
    use super::super::raster::Budget;
    use krilla::page::PageSettings;
    let commands = concat!(
        "slide-start\nslide-title-end\nplace-start 42 55 240 180 false\n",
        "slide-image chart.pdf\nplace-end\nslide-end"
    );
    let (scene, _) = Scene::flow(commands, &[], 10).unwrap();
    let mut pdf = krilla::Document::new();
    pdf.start_page_with(PageSettings::from_wh(100., 50.).unwrap())
        .finish();
    let pdf = pdf.finish().unwrap();
    let mut budget = Budget::default();
    assert!(budget.decode("broken.pdf", vec![1, 2, 3]).is_err());
    let image = budget.decode("chart.pdf", pdf).unwrap();
    let texts = Texts::default();
    let mut deck = target(
        &scene,
        &texts,
        &[],
        &[],
        Images::from([("chart.pdf".into(), image)]),
    );
    deck.prepare(&[]).unwrap();
    for index in 0..2 {
        deck.page(index, &Settings::default(), |page| {
            page.object(0, 0., 0., 1., [0; 3]);
            Ok(())
        })
        .unwrap();
    }
    let mut archive = ZipArchive::new(Cursor::new(deck.finish().unwrap())).unwrap();
    assert_eq!(
        archive
            .file_names()
            .filter(|s| s.starts_with("ppt/media/"))
            .count(),
        1
    );
    let mut png = Vec::new();
    archive
        .by_name("ppt/media/image1.png")
        .unwrap()
        .read_to_end(&mut png)
        .unwrap();
    let mut decoder = png::Decoder::new(Cursor::new(png));
    let header = decoder.read_header_info().unwrap();
    assert_eq!((header.width, header.height), (300, 150));
}

#[test]
fn slide_images_share_one_attachment_and_use_the_placed_rectangle() {
    use super::super::flow::images;
    use std::fs;
    let commands = concat!(
        "slide-start\nslide-title-end\nplace-start 42 55 240 180 false\n",
        "slide-image 図 1.png\nplace-end\nslide-end"
    );
    let (scene, _) = Scene::flow(commands, &[], 10).unwrap();
    let dir = std::env::temp_dir().join(format!("yumark-attachment-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("図 1.png");
    let load = |output| images::load(&scene, &dir.join("book.yu"), output);
    let output = dir.join("out.pptx");
    assert!(load(&output).is_err());
    let mut png = Vec::new();
    png::Encoder::new(&mut png, 2, 1)
        .write_header()
        .unwrap()
        .write_image_data(&[0, 255])
        .unwrap();
    fs::write(&path, &png).unwrap();
    assert!(load(&path).is_err());
    let assets = load(&output).unwrap();
    let bitmap = load(&output)
        .unwrap()
        .remove("図 1.png")
        .unwrap()
        .pdf()
        .unwrap();
    assert_eq!(bitmap.size(), (2, 1));
    fs::remove_file(path).unwrap();
    fs::remove_dir(dir).unwrap();

    let texts = Texts::default();
    let mut deck = target(&scene, &texts, &[], &[], assets);
    deck.prepare(&[]).unwrap();
    let settings = Settings {
        width: 160. * 72. / 25.4,
        height: 90. * 72. / 25.4,
        ..Settings::default()
    };
    for i in 0..2 {
        deck.page(i, &settings, |page| {
            page.object(0, 0., 0., 1., [0; 3]);
            Ok(())
        })
        .unwrap();
    }
    let mut archive = ZipArchive::new(Cursor::new(deck.finish().unwrap())).unwrap();
    let mut bytes = vec![];
    assert_eq!(
        archive
            .file_names()
            .filter(|n| n.starts_with("ppt/media/"))
            .count(),
        1
    );
    archive
        .by_name("ppt/media/image1.png")
        .unwrap()
        .read_to_end(&mut bytes)
        .unwrap();
    assert_eq!(bytes, png);
    let mut part = |name: &str| {
        let mut xml = String::new();
        archive
            .by_name(name)
            .unwrap()
            .read_to_string(&mut xml)
            .unwrap();
        Document::parse(&xml).unwrap();
        xml
    };
    // Beamer's 160 x 90 mm sheet is 36,000 EMU per mm. The image keeps its
    // original position in PDF points on that sheet.
    let xml = part("ppt/presentation.xml");
    let doc = Document::parse(&xml).unwrap();
    let size = doc.descendants().find(|n| n.has_tag_name("sldSz")).unwrap();
    assert_eq!(size.attribute("cx"), Some("5760000"));
    assert_eq!(size.attribute("cy"), Some("3240000"));
    assert!(part("[Content_Types].xml").contains(r#"Extension="png" ContentType="image/png""#));
    for i in 1..=2 {
        let rel = part(&format!("ppt/slides/_rels/slide{i}.xml.rels"));
        assert!(rel.contains(r#"Id="rId2""#));
        assert!(rel.contains(r#"Target="../media/image1.png""#));
        let slide = part(&format!("ppt/slides/slide{i}.xml"));
        assert!(slide.contains(r#"<a:blip r:embed="rId2"/>"#));
        // Aspect ratio 2:1 inside 240 x 180 pt leaves 30 pt above and below.
        assert!(
            slide.contains(r#"<a:off x="533400" y="1079500"/><a:ext cx="3048000" cy="1524000"/>"#)
        );
    }
}
