//! Optional labels for the editor's reading canvas. Work with resolved
//! counter values (including forward references), never with source offsets.
use super::references::Index;
use std::collections::BTreeMap;

fn numbered(s: &str) -> Option<&str> {
    let n = s.split_whitespace().next()?.trim_end_matches('.');
    n.split('.')
        .all(|p| !p.is_empty() && p.bytes().all(|c| c.is_ascii_digit()))
        .then_some(n)
}

fn name(label: &str, heading: &str, section: &str, standalone: bool) -> Option<String> {
    let text = label.trim();
    let title = heading.trim();
    let n = numbered(title).or_else(|| numbered(section))?;
    if text.is_empty() || numbered(text).is_some() || text == title {
        return None;
    }
    let full = if numbered(title).is_some() {
        title
    } else {
        section
    };
    let first = text.split_whitespace().next()?;
    let caption = match first {
        "前へ" | "前の節" | "Previous" | "Prev" | "←" => format!("← {full}"),
        "次へ" | "次の節" | "Next" | "→" => format!("{full} →"),
        "節の初め" | "章の初め" => format!("↑ {full}"),
        "問題に戻る" | "戻る" | "Back" => format!("← {full}"),
        "解答" | "解答と証明" | "解答を開く" | "手掛かり" | "ヒント" | "Hint" | "Solution"
        | "Answer" => format!("{text} {n}"),
        "出典" | "出典へ" | "Source" => format!("{text} {n}"),
        "こちら" | "演習" | "Exercise" | "Here" => full.into(),
        _ if standalone && numbered(title).is_some() && !text.starts_with('第') => full.into(),
        _ => return None,
    };
    (caption != text && caption.chars().count() <= 128).then_some(caption)
}

// Only replace a single plain text run. Leave multi-style links,
// inline mathematics, explicit numeric labels and prose untouched.
pub(super) fn captions(commands: &str, labels: &Index<'_>) -> BTreeMap<usize, String> {
    let mut sections = BTreeMap::new();
    for (_, label) in labels.navigation_labels() {
        if matches!(label.family, "section" | "chapter" | "part") {
            sections.insert(label.paragraph, label.text);
        }
    }
    // An unnumbered source entry can cite a numbered heading. A proof
    // may cite the immediately preceding claim. Only use explicit links.
    let mut about = BTreeMap::new();
    let mut proof = BTreeMap::new();
    let mut count = 0usize;
    for line in commands.lines() {
        if line == "paragraph"
            || [
                "display ",
                "intertext ",
                "sketch ",
                "drawing ",
                "graphic ",
                "grid ",
            ]
            .iter()
            .any(|prefix| line.starts_with(prefix))
        {
            count += 1;
        } else if let Some(key) = line.strip_prefix("text-link ")
            && let Ok(t) = labels.named(key)
            && matches!(t.family, "section" | "chapter" | "part")
            && let Some(n) = numbered(t.text)
        {
            about.entry(count.saturating_sub(1)).or_insert(n);
        } else if let Some(key) = line.strip_prefix("auto-ref ").or_else(|| {
            line.strip_prefix("ref ")
                .and_then(|s| s.split_once(' ').map(|p| p.1))
        }) && let Ok(t) = labels.named(key)
            && matches!(t.family, "theorem" | "lemma" | "proposition" | "corollary")
            && t.paragraph + 2 == count
        {
            proof.insert(count - 1, t.text);
        }
    }
    let mut out = BTreeMap::new();
    let mut group = Vec::new();
    let mut inside = None;
    let mut prose = false;
    let mut anchored = false;
    let mut entry = None;
    let mut finish = |group: &mut Vec<(usize, &str, &str)>, prose: bool, entry: Option<usize>| {
        for (i, key, raw) in group.drain(..) {
            let Ok(target) = labels.named(key) else {
                continue;
            };
            let section = sections
                .range(..=target.paragraph)
                .next_back()
                .map_or("", |(_, s)| *s);
            let heading = if matches!(target.family, "section" | "chapter" | "part") {
                target.text
            } else {
                ""
            };
            let text = raw.trim();
            let mut caption = name(raw, heading, section, !prose);
            if !prose && matches!(text, "全体目次" | "目次" | "Contents" | "Table of contents")
            {
                caption = Some(format!("↑ {text}"));
            } else if text == "証明"
                && let Some(claim) = proof.get(&target.paragraph)
            {
                caption = Some(format!("{claim}の証明"));
            } else if matches!(text, "出典" | "式の出典" | "表の出典" | "含意の出典")
                && let Some(n) = numbered(section)
            {
                let part = about
                    .get(&target.paragraph)
                    .map(|num| format!("（{num}）"))
                    .unwrap_or_default();
                caption = Some(format!("{text} {n}{part}"));
            } else if heading.is_empty()
                && matches!(text, "手掛かり" | "解答")
                && let Some(c) = caption.as_mut()
            {
                c.push_str(" 本文");
            } else if prose
                && !heading.is_empty()
                && let Some(n) = numbered(heading)
                && !text.starts_with('第')
                && !text.contains(['。', '、'])
                && !text.is_empty()
                && numbered(text).is_none()
                && caption.is_none()
                && (entry == Some(i)
                    || heading[n.len()..].trim() == text
                    || heading[n.len()..].trim().starts_with(&format!("{text}　")))
            {
                caption = Some(format!("{n}　{text}"));
            }
            if let Some(value) = caption.filter(|s| s.chars().count() <= 128) {
                out.insert(i, value);
            }
        }
    };
    for (i, line) in commands.lines().enumerate() {
        if line == "paragraph" {
            finish(&mut group, prose, entry);
            prose = false;
            inside = None;
            anchored = false;
            entry = None;
        } else if line.starts_with("anchor texpoint ") {
            anchored = true;
        } else if let Some(key) = line.strip_prefix("text-link ") {
            inside = Some((key, None, false));
        } else if line == "end-link" {
            if let Some((key, Some((j, text)), false)) = inside.take() {
                // At the beginning of a named entry keep even an abbreviated
                // subject label intact. Ordinary prose keeps its authored form.
                if anchored && !prose && group.is_empty() {
                    entry = Some(j);
                }
                group.push((j, key, text));
            }
        } else if let Some(t) = line.strip_prefix("text ") {
            if let Some((_, run, multi)) = inside.as_mut() {
                *multi |= run.replace((i, t)).is_some();
            } else {
                prose |= !t.trim().is_empty();
            }
        } else if line.starts_with("inline ")
            || line.starts_with("auto-ref ")
            || (line.starts_with("heading ") && line != "heading ")
        {
            prose = true;
            if let Some((_, _, multi)) = inside.as_mut() {
                *multi = true;
            }
        }
    }
    finish(&mut group, prose, entry);
    out
}

#[test]
fn forward_and_embedded_labels() {
    let src = "paragraph\ntext-link a\ntext 次へ　略称\nend-link\nparagraph\ntext 参照\ntext-link a\ntext この節\nend-link\nparagraph\nanchor section a\nheading 1.2.3　試験";
    let map = captions(src, &Index::read(src).unwrap());
    let anchored = src
        .replace("text 参照", "anchor texpoint item\nheading ")
        .replace("この節\nend-link", "この節\nend-link\ntext の紹介");
    let entries = captions(&anchored, &Index::read(&anchored).unwrap());
    assert_eq!(entries[&8], "1.2.3　この節");
    assert_eq!(map.len(), 1);
    assert_eq!(map[&2], "1.2.3　試験 →");
    assert_eq!(name("解答", "4.8　秘密", "", false).unwrap(), "解答 4.8");
    assert!(name("1.1　既存", "1.2　別", "", true).is_none());
}
