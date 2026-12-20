//! Portable sidecar for a TeX section and a reviewable Yumark draft.
//! The caller supplies both files. Paths in the map are descriptive only.
use super::tex_draft;
pub(crate) mod math;
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub source: String,
    pub section: Option<usize>,
    pub path: Option<String>,
    pub draft_path: Option<String>,
}

impl Request {
    pub fn convert(self) -> Result<Value, &'static str> {
        self.render(false)
    }

    /// Translate one entire document body, resolving labels across sections.
    /// The host supplies a single buffer. Input commands never open files.
    pub fn convert_document(self) -> Result<Value, &'static str> {
        if self.section.is_some() {
            return Err("document cannot select a section");
        }
        self.render(true)
    }

    fn render(self, whole: bool) -> Result<Value, &'static str> {
        let mut result = tex_draft::render(&self.source, self.section, whole)?;
        if whole || self.section.is_some() {
            let start = result["map"]["section"]["start"]
                .as_u64()
                .ok_or("missing section")?;
            let revision = digest(&self.source);
            let path = self.path.as_deref().unwrap_or("source.tex");
            let draft_path = self.draft_path.as_deref().unwrap_or("main.yu");
            valid_path(path)?;
            valid_path(draft_path)?;
            let source = result["source"].as_str().ok_or("missing draft")?;
            let draft = json!({"path":draft_path,
                "revision":digest(source), "source":source, "review":"pending"});
            let map = &mut result["map"];
            map["format"] = json!("yumark-tex-map");
            map["version"] = json!(1);
            map["offsets"] = json!("utf8-bytes");
            map["hash"] = json!("sha256");
            map["origin"] = json!({"path":path,
                "section_start":start, "revision":revision});
            map["draft"] = draft;
            map["spans_revision"] = json!(spans_revision(
                map["items"].as_array().ok_or("missing map items")?
            )?);
        }
        Ok(result)
    }
}

// The two file digests cannot detect a shifted boundary between adjacent
// items. Keep this independent of JSON formatting and of optional links.
fn spans_revision(items: &[Value]) -> Result<String, &'static str> {
    let mut hash = Sha256::new();
    for item in items {
        for key in ["start", "end", "yu_start", "yu_end"] {
            hash.update(
                item[key]
                    .as_u64()
                    .ok_or("invalid map offset")?
                    .to_be_bytes(),
            );
        }
    }
    Ok(format!("{:x}", hash.finalize()))
}

fn valid_path(path: &str) -> Result<(), &'static str> {
    if path.contains(['\\', ':', '\0']) || path.split('/').any(|p| matches!(p, "" | "." | "..")) {
        return Err("expected a project-relative map path");
    }
    Ok(())
}

/// Check the entire input pair before allowing byte-offset navigation.
/// A successful check says nothing about translation quality or current
/// Kyogo approvals. Extra provenance may be attached to each item.
pub fn verify(map: &Value, tex: &str, yu: &str) -> Result<usize, &'static str> {
    if map["format"] != "yumark-tex-map"
        || map["version"] != 1
        || map["offsets"] != "utf8-bytes"
        || map["hash"] != "sha256"
    {
        return Err("unsupported Yumark TeX map");
    }
    let origin = &map["origin"];
    let draft = &map["draft"];
    for file in [origin, draft] {
        valid_path(file["path"].as_str().ok_or("missing map path")?)?;
    }
    if origin["revision"] != digest(tex) {
        return Err("TeX source changed");
    }
    if draft["review"] != "pending"
        || draft["revision"] != digest(draft["source"].as_str().ok_or("missing draft snapshot")?)
    {
        return Err("invalid draft snapshot");
    }
    if draft["source"] != yu {
        return Err("Yumark draft changed");
    }
    let pos = |v: &Value| {
        v.as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid map offset")
    };
    let mut at = pos(&origin["section_start"])?;
    if at != pos(&map["section"]["start"])? {
        return Err("inconsistent section start");
    }
    let mut last = None;
    let items = map["items"]
        .as_array()
        .filter(|v| !v.is_empty())
        .ok_or("missing map items")?;
    for item in items {
        let (start, end) = (pos(&item["start"])?, pos(&item["end"])?);
        let (left, right) = (pos(&item["yu_start"])?, pos(&item["yu_end"])?);
        if start != at || start >= end || tex.get(start..end).is_none_or(|s| item["original"] != s)
        {
            return Err("invalid TeX span");
        }
        if last.is_some_and(|p| p != left) || left >= right || yu.get(left..right).is_none() {
            return Err("invalid Yumark span");
        }
        last = Some(right);
        at = end;
    }
    if at != pos(&map["section"]["end"])? {
        return Err("incomplete TeX section");
    }
    if map["spans_revision"] != spans_revision(items)? {
        return Err("map spans changed");
    }
    if let Some(index) = map.get("math") {
        math::verify(index, items, tex, yu)?;
    }
    Ok(items.len())
}

fn digest(source: &str) -> String {
    format!("{:x}", Sha256::digest(source.as_bytes()))
}

#[test]
fn map_requires_matching_buffers_and_utf8_spans() {
    let tex = "\\section{題}\r\n\r\n本文。\r\n";
    let output = Request {
        source: tex.into(),
        section: Some(0),
        path: Some("a/b.tex".into()),
        draft_path: Some("c/d.yu".into()),
    }
    .convert()
    .unwrap();
    let mut map = output["map"].clone();
    let yu = output["source"].as_str().unwrap();
    assert_eq!(map["draft"]["path"], "c/d.yu");
    assert_eq!(map["origin"]["path"], "a/b.tex");
    assert_eq!(verify(&map, tex, yu), Ok(2));
    assert_eq!(
        verify(&map, &tex.replace('\r', ""), yu),
        Err("TeX source changed")
    );
    assert_eq!(
        verify(&map, tex, &format!("{yu} ")),
        Err("Yumark draft changed")
    );
    let mut invalid = map.clone();
    invalid["origin"]["path"] = json!("../a.tex");
    assert!(verify(&invalid, tex, yu).is_err());
    invalid = map.clone();
    invalid["items"][1]["yu_end"] = json!(u64::MAX);
    assert_eq!(verify(&invalid, tex, yu), Err("invalid Yumark span"));
    invalid = map.clone();
    invalid["items"][0]["yu_start"] = json!(0);
    assert_eq!(verify(&invalid, tex, yu), Err("map spans changed"));
    let boundary = map["items"][0]["yu_end"].as_u64().unwrap() - 1;
    invalid = map.clone();
    invalid["items"][0]["yu_end"] = json!(boundary);
    invalid["items"][1]["yu_start"] = json!(boundary);
    assert_eq!(verify(&invalid, tex, yu), Err("map spans changed"));
    map["items"][0]["yu_start"] = json!(yu.find('題').unwrap() + 1);
    assert_eq!(verify(&map, tex, yu), Err("invalid Yumark span"));
    map["version"] = json!(2);
    assert_eq!(verify(&map, tex, yu), Err("unsupported Yumark TeX map"));
}
