//! A single master and blank layout. Relationships are relative to the
//! part that owns them. No slide requires external images or a template.
use std::{
    fmt::Write as _,
    io::{Cursor, Write as _},
};
use zip::{ZipWriter, result::ZipResult, write::SimpleFileOptions};

const NS: &str = concat!(
    r#"xmlns:p="http://schemas.openxmlformats.org/presentationml/2006/main" "#,
    r#"xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" "#,
    r#"xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships""#
);
const ROOT: &str = concat!(
    r#"<p:spTree><p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/>"#,
    "</p:nvGrpSpPr><p:grpSpPr/>"
);
const COLORS: &str = "<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr>";

fn relationships(targets: &[(&str, &str)]) -> String {
    let mut xml = String::from(
        r#"<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">"#,
    );
    for (i, (kind, path)) in targets.iter().enumerate() {
        write!(xml, r#"<Relationship Id="rId{}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/{kind}" Target="{path}"/>"#, i + 1).unwrap();
    }
    xml.push_str("</Relationships>");
    xml
}

fn theme() -> String {
    let mut theme = String::from(concat!(
        r#"<a:theme xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" name="Yumark">"#,
        r#"<a:themeElements><a:clrScheme name="Yumark">"#
    ));
    for (name, color) in [
        ("dk1", "000000"),
        ("lt1", "FFFFFF"),
        ("dk2", "203344"),
        ("lt2", "EBF1F4"),
        ("accent1", "006170"),
        ("accent2", "BC5535"),
        ("accent3", "33669F"),
        ("accent4", "9A7131"),
        ("accent5", "78854A"),
        ("accent6", "886894"),
        ("hlink", "1760A4"),
        ("folHlink", "74427D"),
    ] {
        write!(theme, r#"<a:{name}><a:srgbClr val="{color}"/></a:{name}>"#).unwrap();
    }
    theme.push_str(r#"</a:clrScheme><a:fontScheme name="Yumark">"#);
    for role in ["majorFont", "minorFont"] {
        write!(theme, r#"<a:{role}><a:latin typeface="Arial"/><a:ea typeface="Yu Gothic"/><a:cs typeface="Arial"/></a:{role}>"#).unwrap();
    }
    // Office's style matrix has three entries of every kind. Each generated
    // slide sets its own explicit color, stroke, and font for each shape.
    let fill = r#"<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>"#;
    let fills = fill.repeat(3);
    let mut lines = String::new();
    for width in [6350, 12700, 19050] {
        write!(
            lines,
            r#"<a:ln w="{width}">{fill}<a:prstDash val="solid"/></a:ln>"#
        )
        .unwrap();
    }
    let effects = "<a:effectStyle><a:effectLst/></a:effectStyle>".repeat(3);
    write!(theme, r#"</a:fontScheme><a:fmtScheme name="Yumark"><a:fillStyleLst>{fills}</a:fillStyleLst><a:lnStyleLst>{lines}</a:lnStyleLst><a:effectStyleLst>{effects}</a:effectStyleLst><a:bgFillStyleLst>{fills}</a:bgFillStyleLst></a:fmtScheme></a:themeElements></a:theme>"#).unwrap();
    theme
}

pub(super) struct Page {
    pub xml: String,
    pub pictures: Vec<String>,
}

pub(super) fn build(
    [w, h]: [i64; 2],
    slides: Vec<Page>,
    images: super::Images,
) -> ZipResult<Vec<u8>> {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    let mut add = |part: &str, xml: &str| -> ZipResult<()> {
        zip.start_file(
            part,
            SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
        )?;
        zip.write_all(br#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>"#)?;
        zip.write_all(xml.as_bytes())?;
        Ok(())
    };
    add(
        "_rels/.rels",
        &relationships(&[("officeDocument", "ppt/presentation.xml")]),
    )?;
    let mut types = String::from(concat!(
        r#"<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">"#,
        r#"<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>"#,
        r#"<Default Extension="xml" ContentType="application/xml"/>"#
    ));
    for ext in ["png", "jpeg"] {
        if images.values().any(|image| image.extension == ext) {
            write!(
                types,
                r#"<Default Extension="{ext}" ContentType="image/{ext}"/>"#
            )
            .unwrap();
        }
    }
    // Use generated ASCII package paths and a single copy of each file.
    let media = images
        .iter()
        .enumerate()
        .map(|(i, (name, raster))| {
            (
                name,
                format!("../media/image{}.{}", i + 1, raster.extension),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut register = |path: &str, kind: &str| {
        write!(types, r#"<Override PartName="/ppt/{path}.xml" ContentType="application/vnd.openxmlformats-officedocument.{kind}+xml"/>"#).unwrap();
    };
    register("presentation", "presentationml.presentation.main");
    register("slideMasters/slideMaster1", "presentationml.slideMaster");
    register("slideLayouts/slideLayout1", "presentationml.slideLayout");
    register("theme/theme1", "theme");
    add("ppt/theme/theme1.xml", &theme())?;
    let clear =
        r#"<p:bg><p:bgPr><a:solidFill><a:srgbClr val="FFFFFF"/></a:solidFill></p:bgPr></p:bg>"#;
    let palette = concat!(
        r#"<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" "#,
        r#"accent1="accent1" accent2="accent2" accent3="accent3" accent4="accent4" "#,
        r#"accent5="accent5" accent6="accent6" hlink="hlink" folHlink="folHlink"/>"#
    );
    add(
        "ppt/slideMasters/slideMaster1.xml",
        &format!(
            r#"<p:sldMaster {NS}><p:cSld>{clear}{ROOT}</p:spTree></p:cSld>{palette}<p:sldLayoutIdLst><p:sldLayoutId id="2147483649" r:id="rId1"/></p:sldLayoutIdLst></p:sldMaster>"#
        ),
    )?;
    add(
        "ppt/slideMasters/_rels/slideMaster1.xml.rels",
        &relationships(&[
            ("slideLayout", "../slideLayouts/slideLayout1.xml"),
            ("theme", "../theme/theme1.xml"),
        ]),
    )?;
    add(
        "ppt/slideLayouts/slideLayout1.xml",
        &format!(
            r#"<p:sldLayout {NS} type="blank" preserve="1"><p:cSld name="Blank">{ROOT}</p:spTree></p:cSld>{COLORS}</p:sldLayout>"#
        ),
    )?;
    add(
        "ppt/slideLayouts/_rels/slideLayout1.xml.rels",
        &relationships(&[("slideMaster", "../slideMasters/slideMaster1.xml")]),
    )?;

    let mut presentation = format!(
        r#"<p:presentation {NS}><p:sldMasterIdLst><p:sldMasterId id="2147483648" r:id="rId1"/></p:sldMasterIdLst><p:sldIdLst>"#
    );
    let links = (1..=slides.len())
        .map(|i| format!("slides/slide{i}.xml"))
        .collect::<Vec<_>>();
    let mut targets = vec![("slideMaster", "slideMasters/slideMaster1.xml")];
    for (i, content) in slides.into_iter().enumerate() {
        register(&format!("slides/slide{}", i + 1), "presentationml.slide");
        targets.push(("slide", &links[i]));
        write!(
            presentation,
            r#"<p:sldId id="{}" r:id="rId{}"/>"#,
            i + 256,
            i + 2
        )
        .unwrap();
        let mut xml = format!("<p:sld {NS}><p:cSld>{ROOT}");
        xml.push_str(&content.xml);
        let mut relations = vec![("slideLayout", "../slideLayouts/slideLayout1.xml")];
        relations.extend(
            content
                .pictures
                .iter()
                .map(|name| ("image", media[name].as_str())),
        );
        write!(xml, "</p:spTree></p:cSld>{COLORS}</p:sld>").unwrap();
        add(&format!("ppt/{}", links[i]), &xml)?;
        add(
            &format!("ppt/slides/_rels/slide{}.xml.rels", i + 1),
            &relationships(&relations),
        )?;
    }
    write!(presentation, r#"</p:sldIdLst><p:sldSz cx="{w}" cy="{h}" type="custom"/><p:notesSz cx="6858000" cy="9144000"/></p:presentation>"#).unwrap();
    add("ppt/presentation.xml", &presentation)?;
    add("ppt/_rels/presentation.xml.rels", &relationships(&targets))?;
    types.push_str("</Types>");
    add("[Content_Types].xml", &types)?;
    for (name, part) in media {
        zip.start_file(
            format!("ppt/{}", part.trim_start_matches("../")),
            SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
        )?;
        zip.write_all(images[name].data.as_ref())?;
    }
    Ok(zip.finish()?.into_inner())
}
