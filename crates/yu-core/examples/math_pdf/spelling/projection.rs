//! Replace only the visible output of a checked embedding. Leave math
//! node definitions in order: later boxes refer to their absolute indices.
use super::{Path, Proof, Replacement, Reveal, placement, records};

impl Reveal {
    pub(crate) fn project(
        &self,
        canonical: &Proof,
        original: &str,
        commands: &str,
        child: Option<usize>,
        layout: impl FnOnce(&str) -> Option<Proof>,
    ) -> Option<Proof> {
        let raw = original.get(self.start..self.end)?;
        let (entry, _) = self.embedding(canonical, raw)?;
        if placement(raw) {
            return None;
        }
        let mut enter = format!("enter embed:{}:{}", self.start, self.end);
        if let Some(id) = child {
            enter.push_str(&format!(":{id}"));
        }
        let mut view = layout(&projected(commands, &enter, raw)?)?;
        // There is no synthetic source file. Outside the embedding the
        // original byte offsets are already correct, including in parents.
        self.restore(
            Path::new(&canonical.entry),
            original,
            entry.file.as_ref(),
            &Replacement {
                call: self.start..self.end,
                end: self.end,
            },
            &mut view.entries,
        )?;
        Some(view)
    }
}

fn projected(commands: &str, enter: &str, raw: &str) -> Option<String> {
    let text = records(raw);
    let mut out = String::with_capacity(commands.len());
    let mut found = false;
    let mut lines = commands.split_inclusive('\n');
    while let Some(line) = lines.next() {
        if line.starts_with("defer ") {
            return None;
        }
        out.push_str(line);
        if line.strip_suffix('\n') == Some(enter) {
            write_site(&mut lines, &mut out, &text)?;
            found = true;
        }
    }
    found.then_some(out)
}

fn write_site<'a>(
    lines: &mut impl Iterator<Item = &'a str>,
    out: &mut String,
    text: &str,
) -> Option<()> {
    let mut literal = false;
    let mut display = None;
    for line in lines {
        let command = line.strip_suffix('\n').unwrap_or(line);
        let op = command.split_once(' ').map_or(command, |(op, _)| op);
        match op {
            // Quoted prose inside a title or inline style no longer owns
            // the replacement. A nested command has its own behaviour.
            "enter" if !literal && command.starts_with("enter text:") => literal = true,
            "leave" if literal => literal = false,
            "leave" => {
                display?;
                out.push_str(line);
                return Some(());
            }
            "ink" | "style" | "block" | "shift" | "pair" | "glyph" | "sized" | "mtext"
            | "ldots" | "cdots" | "bars" | "brace" | "vstack" | "stroke" | "paint" | "blank" => {
                out.push_str(line)
            }
            "text" | "inline" | "ref" | "auto-ref" | "prefix-ref" | "display" => {
                let block = op == "display";
                if let Some(previous) = display {
                    if previous != block {
                        return None;
                    }
                    // Several aligned rows belong to one source spelling.
                    continue;
                }
                if block {
                    out.push_str("paragraph\n");
                }
                out.push_str(text);
                display = Some(block);
            }
            // Includes labels, notes, citations, panels and deferred boxes.
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_nodes_keep_following_math_indices_and_other_modules() {
        let enter = "enter embed:0:5";
        let site = format!("{enter}\nink 0 0 0\nstyle 0 10\nglyph 0 7\ninline 0 1 1 1\nleave\n");
        let child = site.replace(enter, "enter embed:0:5:1");
        let tail = "glyph 0 9\ninline 3 1 1 1\n";
        let commands = format!("{site}{child}{site}{tail}");
        let view = projected(&commands, enter, "$π+x$").unwrap();
        let expanded = site.replace("inline 0 1 1 1", "text $π+x$");
        assert_eq!(view, format!("{expanded}{child}{expanded}{tail}"));
    }

    #[test]
    fn expanding_math_keeps_the_inkless_box_in_the_scene() {
        let site =
            "enter embed:0:8\nblank\ninline 0 1000 0 0\nleave\nglyph 0 2\ninline 1 100 1 1\n";
        let view = projected(site, "enter embed:0:8", "$quad()$").unwrap();
        assert_eq!(view, site.replace("inline 0 1000 0 0", "text $quad()$"));
    }

    #[test]
    fn multiline_math_is_a_single_paragraph_of_plain_records() {
        let commands = "enter embed:0:9\nblock auto 0 8\nglyph 0 1\ndisplay 0 1 1 1\nglyph 0 2\ndisplay 1 1 1 1\nleave";
        let view = projected(commands, "enter embed:0:9", "$$\r\nleave\n$$").unwrap();
        assert_eq!(
            view,
            "enter embed:0:9\nblock auto 0 8\nglyph 0 1\nparagraph\ntext $$\nnewline\ntext leave\nnewline\ntext $$\nglyph 0 2\nleave"
        );
    }

    #[test]
    fn do_not_replay_effectful_or_unsupported_output_even_in_one_copy() {
        let enter = "enter embed:0:5";
        let text = format!("{enter}\ntext safe\nleave\n");
        for part in [
            "defer 2 8",
            "anchor section test",
            "enter embed:1:3\ntext inner\nleave",
            "place-start 0 1 2 3 true",
            "tag (3)",
            "paragraph",
            "citation key",
        ] {
            let commands = format!("{text}{enter}\n{part}\ntext content\nleave\n");
            assert!(projected(&commands, enter, "$x$").is_none(), "{part}");
        }
        assert!(projected(&format!("{text}defer 0 8\n"), enter, "$x$").is_none());
        assert!(projected(&format!("{text}{enter}\ntext missing close"), enter, "$x$").is_none());
    }
}
