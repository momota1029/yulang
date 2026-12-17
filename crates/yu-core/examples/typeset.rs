//! Text preview, or `--features pdf -- --pdf FONT CONFIG OUTPUT` with
//! byte-counted paragraphs on stdin (see examples/yumark_paper.yu).
use std::{env, io, num::NonZeroU32, process::ExitCode};
use yu_core::typeset::{Error, typeset};

#[cfg(all(feature = "pdf", feature = "syntax"))]
#[path = "typeset/positions.rs"]
mod positions;

fn preview() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let first = args.next();
    #[cfg(feature = "pdf")]
    if first.as_deref() == Some("--pdf") {
        return paper(args);
    }
    if first.as_deref() == Some("--check-weighted") {
        return compare_weighted();
    }
    let joint = matches!(first.as_deref(), Some("--joint" | "--check-joint"));
    if matches!(first.as_deref(), Some("--check" | "--check-joint")) {
        return compare(joint);
    }
    let mut args = first
        .into_iter()
        .chain(args)
        .skip(usize::from(joint))
        .peekable();
    let flow = args.next_if(|s| s == "--flow").is_some();
    let mut dimension = || {
        args.next()
            .and_then(|s| s.parse::<NonZeroU32>().ok())
            .ok_or("usage: typeset [--joint] [--flow] COLUMNS LINES [PARAGRAPH ...] (positive dimensions)")
    };
    let columns = dimension()?;
    let height = dimension()?;
    let paragraphs: Vec<_> = if flow {
        if args.next().is_some() {
            return Err("expected --flow COLUMNS LINES".into());
        }
        read_flow(&io::read_to_string(io::stdin()).map_err(|e| e.to_string())?)?
    } else {
        args.collect()
    };
    let doc = solve(joint, &paragraphs, columns, height).map_err(|e| format!("{e:?}"))?;
    let mut lines = paragraphs
        .iter()
        .zip(&doc.paragraphs)
        .flat_map(|(text, p)| {
            p.lines
                .iter()
                .map(move |line| &text[line.source.start..line.visible_end])
        });
    for (index, count) in doc.pages.lines.iter().enumerate() {
        println!("--- {} ---", index + 1);
        for text in lines.by_ref().take(*count as usize) {
            println!("{text}");
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    if let Err(msg) = preview() {
        eprintln!("{msg}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

// The first line of the original format is always an unsigned byte count.
fn read_flow(input: &str) -> Result<Vec<String>, String> {
    let mut input = input;
    let mut out = Vec::new();
    while !input.is_empty() {
        out.push(read_text(&mut input)?);
    }
    Ok(out)
}

fn read_text(input: &mut &str) -> Result<String, String> {
    let (count, rest) = input.split_once('\n').ok_or("missing byte count")?;
    let bytes = count.parse::<usize>().map_err(|_| "invalid byte count")?;
    let (text, next) = rest.split_at_checked(bytes).ok_or("invalid UTF-8 extent")?;
    *input = next
        .strip_prefix('\n')
        .ok_or("missing paragraph terminator")?;
    Ok(text.to_owned())
}

#[cfg(feature = "pdf")]
fn read_manuscript(
    input: &str,
    settings: &mut yu_core::typeset::pdf::Settings,
) -> Result<Vec<String>, String> {
    use yu_core::typeset::Policy;
    let Some(mut input) = input.strip_prefix("Yumark/1\n") else {
        return read_flow(input);
    };
    let mut number = |name: &str| -> Result<u16, String> {
        let (value, next) = input
            .split_once('\n')
            .ok_or_else(|| format!("missing {name}"))?;
        input = next;
        value.parse().map_err(|_| format!("invalid {name}"))
    };
    let policy = Policy {
        target: number("target")?.try_into().map_err(|_| "invalid target")?,
        line: number("line")?,
        tail: number("tail")?,
        tracking: number("tracking")?,
        page: number("page")?,
        gap: number("gap")?,
        low: number("low")?,
        normal: number("normal")?,
        high: number("high")?,
    };
    let mut paragraphs = Vec::new();
    let mut headings = Vec::new();
    while !input.is_empty() {
        let (kind, next) = input.split_once('\n').ok_or("missing paragraph type")?;
        headings.push(match kind {
            "H" => true,
            "P" => false,
            _ => return Err(format!("unknown paragraph type: {kind}")),
        });
        input = next;
        paragraphs.push(read_text(&mut input)?);
    }
    settings.manuscript = Some((policy, headings));
    Ok(paragraphs)
}

// Compare full line ends and page counts to Yulang.WeightedLayout.
fn compare_weighted() -> Result<(), String> {
    use yu_core::typeset::{Policy, typeset_weighted};
    for line in io::stdin().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let (w, h, text, heads, [line, tail, page, gap, low, normal, high]): (
            NonZeroU32,
            NonZeroU32,
            Vec<String>,
            Vec<bool>,
            [u16; 7],
        ) = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        let policy = Policy {
            target: 40,
            line,
            tail,
            tracking: 1,
            page,
            gap,
            low,
            normal,
            high,
        };
        match typeset_weighted(&text, w, h, 1_000_000, policy, &heads) {
            Ok(doc) => {
                let ends: Vec<_> = doc
                    .paragraphs
                    .iter()
                    .flat_map(|p| p.lines.iter().map(|l| l.source.end))
                    .collect();
                println!("{ends:?}/{:?}", doc.pages.lines);
            }
            Err(Error::NoPagination) => println!("no pages"),
            Err(e) => return Err(format!("{e:?}")),
        }
    }
    Ok(())
}

// One JSON problem per line from tools/census/LineBreaking.lean.
fn solve(
    joint: bool,
    paragraphs: &[String],
    width: NonZeroU32,
    height: NonZeroU32,
) -> Result<yu_core::typeset::Document, Error> {
    if joint {
        yu_core::typeset::typeset_joint(paragraphs, width, height, 1_000_000)
    } else {
        typeset(paragraphs, width, height, 1_000_000)
    }
}

fn compare(joint: bool) -> Result<(), String> {
    for line in io::stdin().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let (width, height, text): (NonZeroU32, NonZeroU32, Vec<String>) =
            serde_json::from_str(&line).map_err(|e| e.to_string())?;
        match solve(joint, &text, width, height) {
            Ok(doc) => {
                for p in &doc.paragraphs {
                    let ends: Vec<_> = p.lines.iter().map(|l| l.source.end).collect();
                    print!("{ends:?}/{} ", p.squared_slack);
                }
                println!("{:?}/{}", doc.pages.lines, doc.pages.squared_slack);
            }
            Err(Error::NoPagination) => println!("no pages"),
            Err(Error::TooWide { .. }) => println!("too wide"),
            Err(e) => return Err(format!("{e:?}")),
        }
    }
    Ok(())
}

#[test]
fn flow_is_byte_counted_even_for_empty_or_multiline_paragraphs() {
    assert_eq!(read_flow("0\n\n5\n文\na\n").unwrap(), ["", "文\na"]);
    for bad in ["invalid", "1\n文\n", "0\n", "5\nx\n"] {
        assert!(read_flow(bad).is_err());
    }
}

#[cfg(feature = "syntax")]
#[test]
fn render_the_yumark_example_once_and_reflow_its_output() {
    use yu_core::effect::nominal::syntax::Prelude;
    let src = include_str!("../../../examples/yumark_blocks.yu")
        .split_once("say (web())")
        .unwrap()
        .0;
    let program = format!(
        "{src}\nmy emit (s:str) = {{say (std::text::str::to_bytes s).len; say s}}\nlayout().paragraphs.map emit\n"
    );
    let script = Prelude::standard()
        .unwrap()
        .compile_script(program.into())
        .unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 128).unwrap();
    let s = String::from_utf8(out).unwrap();
    let paragraphs = read_flow(&s).unwrap();
    assert_eq!(paragraphs, ["行間と余白", "0 < x && x < 1"]);
    let preview = |width| {
        typeset(
            &paragraphs,
            NonZeroU32::new(width).unwrap(),
            NonZeroU32::new(3).unwrap(),
            100,
        )
        .unwrap()
    };
    let narrow = preview(6);
    assert_eq!(narrow.pages.lines, [2, 3]);
    assert_eq!(preview(16).pages.lines, [2]);
}

#[cfg(feature = "pdf")]
fn paper(args: impl Iterator<Item = String>) -> Result<(), String> {
    use std::fs;
    use yu_core::typeset::pdf::{self, Link, Settings};
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Options {
        #[serde(default)]
        settings: Settings,
        #[serde(default)]
        links: Vec<Link>,
    }
    let paths = args.collect::<Vec<_>>();
    let [font, config, output, rest @ ..] = paths.as_slice() else {
        return Err("usage: typeset --pdf FONT CONFIG OUTPUT".into());
    };
    let read = |path: &str| fs::read(path).map_err(|e| format!("{path}: {e}"));
    let mut options: Options =
        serde_json::from_slice(&read(config)?).map_err(|e| format!("{config}: {e}"))?;
    let paragraphs = read_manuscript(
        &io::read_to_string(io::stdin()).map_err(|e| e.to_string())?,
        &mut options.settings,
    )?;
    #[cfg(feature = "syntax")]
    let mut map = match rest {
        [] => None,
        [flag, path] if flag == "--ordered-map" => {
            Some(positions::Map::ordered(path, &paragraphs)?)
        }
        _ => return Err("expected --ordered-map SOURCE".into()),
    };
    #[cfg(not(feature = "syntax"))]
    if !rest.is_empty() {
        return Err("source mapping requires the syntax feature".into());
    }
    #[cfg(feature = "syntax")]
    let mut collect = map.as_mut().map(|m| move |p| m.push(p));
    let bytes = pdf::render_with_positions(
        &paragraphs,
        read(font)?,
        &options.settings,
        &options.links,
        1_000_000,
        #[cfg(feature = "syntax")]
        collect.as_mut().map(|f| f as &mut dyn FnMut(_)),
        #[cfg(not(feature = "syntax"))]
        None,
    )
    .map_err(|e| match e {
        pdf::Error::MissingGlyph {
            paragraph,
            bytes,
            text,
        } => format!(
            "{font}: missing glyph for {text:?} in paragraph {} at bytes {bytes:?}",
            paragraph + 1
        ),
        pdf::Error::InsideCluster {
            index,
            paragraph,
            byte,
        } => format!(
            "link {} splits a glyph cluster in paragraph {} at byte {byte}",
            index + 1,
            paragraph + 1
        ),
        other => format!("{other:?}"),
    })?;
    fs::write(output, bytes).map_err(|e| format!("{output}: {e}"))?;
    #[cfg(feature = "syntax")]
    if let Some(result) = map {
        serde_json::to_writer(io::stdout().lock(), &result).map_err(|e| e.to_string())?;
    }
    Ok(())
}
