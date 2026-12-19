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
    let mut deck = target(&scene, &texts, &[], &[]);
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
    let mut deck = target(&scene, &texts, &[], &[]);
    let mut size = Settings::default();
    deck.page(0, &size, |_| Ok(())).unwrap();
    size.width += 1.;
    assert!(matches!(
        deck.page(1, &size, |_| Ok(())),
        Err(Error::Geometry)
    ));
}
