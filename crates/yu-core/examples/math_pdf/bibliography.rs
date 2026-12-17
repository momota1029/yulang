//! Resolve references before building the paragraph index. A template
//! contributes the mark for each ordinal and the text for each work.
//! Reorder text, never rerun an embedding or move its style commands.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

struct Work<'a> {
    text: &'a str,
    index: usize,
    site: Option<&'a str>,
}

fn item(line: &str) -> Result<(&str, &str, &str), String> {
    let mut fields = line.splitn(3, '\t');
    match (fields.next(), fields.next(), fields.next()) {
        (Some(key), Some(mark), Some(text))
            if !key.is_empty() && !mark.is_empty() && !text.is_empty() =>
        {
            Ok((key, mark, text))
        }
        _ => Err("expected a work key, citation mark and formatted entry".into()),
    }
}

pub(super) fn resolve(commands: String) -> Result<String, String> {
    if !commands
        .lines()
        .any(|s| s == "catalogue" || s.starts_with("work ") || s.starts_with("citation "))
    {
        return Ok(commands);
    }
    let mut works = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut sites = Vec::new();
    let mut catalogue = false;
    for (line, command) in commands.lines().enumerate() {
        if let Some(site) = command.strip_prefix("enter ") {
            sites.push(site);
        } else if command == "leave" {
            sites.pop();
        } else if command == "catalogue" {
            // Ordinals start at one in each list. Never transfer a work
            // to an unrelated list or silently print two different [1]s.
            if catalogue {
                return Err("multiple bibliography lists are not supported".into());
            }
            catalogue = true;
        } else if let Some(spec) = command.strip_prefix("work ") {
            let (key, _, text) = item(spec)?;
            let index = works.len() + 1;
            let site = sites.last().copied();
            if let Some(prev) = works.insert(key, Work { text, index, site }) {
                let location = |n: usize, site: Option<&str>| match site {
                    Some(s) => format!("entry {n} at source {s}"),
                    None => format!("entry {n}"),
                };
                return Err(format!(
                    "duplicate bibliography key {key:?} at {} and {}",
                    location(prev.index, prev.site),
                    location(index, site)
                ));
            }
        } else if let Some(key) = command.strip_prefix("citation ")
            && seen.insert(key)
        {
            order.push((key, line + 1, sites.last().copied()));
        }
    }
    for &(key, line, site) in &order {
        if !works.contains_key(key) {
            let at = site.map_or_else(|| format!("command {line}"), |s| format!("source {s}"));
            return Err(format!("unknown bibliography key {key:?} at {at}"));
        }
    }

    let mut out = String::with_capacity(commands.len());
    let mut targets = order.into_iter();
    for command in commands.lines() {
        if let Some(spec) = command.strip_prefix("work ") {
            if let Some((key, _, _)) = targets.next() {
                let (_, mark, _) = item(spec)?;
                writeln!(
                    out,
                    "paragraph\nwork-anchor {key}\nheading {mark}\ntext  {}",
                    works[key].text
                )
                .unwrap();
            }
        } else if command != "catalogue" {
            writeln!(out, "{command}").unwrap();
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encounter_order_matches_list_fold() {
        // Compare the indexed implementation to CitationOrder.collect on
        // every word of length at most six over three distinct keys.
        for len in 0..=6 {
            for mut word in 0..3usize.pow(len) {
                let mut input = String::from("catalogue\n");
                let mut expected = String::new();
                let mut seen = Vec::new();
                for (i, key) in ["γ", "α", "β"].into_iter().enumerate() {
                    writeln!(input, "work {key}\t[{}]\tentry {key}", i + 1).unwrap();
                }
                for _ in 0..len {
                    let key = ["α", "β", "γ"][word % 3];
                    word /= 3;
                    if !seen.contains(&key) {
                        seen.push(key);
                        writeln!(
                            expected,
                            "paragraph\nwork-anchor {key}\nheading [{}]\ntext  entry {key}",
                            seen.len()
                        )
                        .unwrap();
                    }
                    writeln!(input, "citation {key}").unwrap();
                }
                expected.push_str(&input[input.find("citation ").unwrap_or(input.len())..]);
                assert_eq!(resolve(input).unwrap(), expected);
            }
        }
    }

    #[test]
    fn unrelated_lists_cannot_exchange_entries() {
        let commands = "catalogue\nwork a\t[1]\tA\ncatalogue\nwork b\t[1]\tB\ncitation b\n";
        assert!(
            resolve(commands.into())
                .unwrap_err()
                .contains("multiple bibliography")
        );
    }
}
