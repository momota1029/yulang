//! Reuse one expansion while its spelling changes. The temporary program
//! stays frozen. Only its literal text records enter the next layout.
use super::{DraftMapping, Path, Proof, Reveal, eligible, replace};
use std::fmt::Write;

impl Reveal {
    pub(crate) fn rewrite(
        &self,
        commands: &str,
        original: &str,
        text: &str,
    ) -> Result<(String, DraftMapping), String> {
        let target = self.start..self.end;
        let raw = original.get(target.clone()).ok_or("invalid draft range")?;
        // A block starts after a synthetic separator. Only an inline
        // expansion can have a main-file entry at the original offset.
        let inline = format!("enter embed:{}:", self.start);
        let block = !commands.lines().any(|line| {
            line.strip_prefix(&inline)
                .is_some_and(|end| !end.contains(':'))
        });
        if !eligible(raw, block) {
            return Err("ineligible draft range".into());
        }
        let (_, replacement) = replace(original, target.clone(), block);
        let call = &replacement.call;
        let enter = format!("enter embed:{}:{}\n", call.start, call.end);
        let before = records(raw);
        let after = records(text);
        let mut lines = commands.split_inclusive('\n');
        let mut out = String::with_capacity(commands.len());
        let mut found = false;
        while let Some(line) = lines.next() {
            out.push_str(line);
            if line != enter {
                continue;
            }
            // The same argument can be rendered more than once. Check
            // every copy, including its closing boundary, before reuse.
            for prefix in ["ink ", "style "] {
                let record = lines
                    .next()
                    .filter(|s| s.starts_with(prefix))
                    .ok_or("unexpected draft formatting")?;
                out.push_str(record);
            }
            for old in before.split_inclusive('\n') {
                if lines.next() != Some(old) {
                    return Err("draft text differs from captured spelling".into());
                }
            }
            let close = lines
                .next()
                .filter(|s| matches!(*s, "leave\n" | "leave"))
                .ok_or("unexpected command in draft spelling")?;
            out.push_str(&after);
            out.push_str(close);
            found = true;
        }
        if !found {
            return Err("draft embedding not found".into());
        }
        let mut source = original.to_owned();
        source.replace_range(target, text);
        Ok((
            out,
            DraftMapping {
                target: Reveal {
                    end: self.start + text.len(),
                    ..self.clone()
                },
                source,
                replacement,
            },
        ))
    }
}

// Match write_text in std::mark. A stray carriage return is also a
// newline here, so the draft cannot smuggle a command across records.
fn records(text: &str) -> String {
    let mut out = String::new();
    for (i, line) in text.replace("\r\n", "\n").split(['\r', '\n']).enumerate() {
        if i != 0 {
            out.push_str("newline\n");
        }
        writeln!(out, "text {line}").unwrap();
    }
    out
}

impl DraftMapping {
    pub(crate) fn restore(&self, view: &mut Proof) -> Result<(), String> {
        let root = Path::new(&view.entry);
        if self.target.file != root {
            return Err("draft must belong to the main manuscript".into());
        }
        self.target
            .restore(
                root,
                &self.source,
                None,
                &self.replacement,
                &mut view.entries,
            )
            .ok_or_else(|| "invalid draft source mapping".into())
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::site;
    use super::*;

    #[test]
    fn change_every_main_copy_only_and_keep_effects_outside_text() {
        let original = "前$x$後";
        let reveal = Reveal {
            file: "main.yu".into(),
            start: 3,
            end: 6,
        };
        let (_, r) = replace(original, 3..6, false);
        let enter = format!("enter embed:3:{}", r.call.end);
        let old = format!("{enter}\nink 0 0 0\nstyle 0 10\ntext $x$\nleave\n");
        let child = old.replace(&enter, &format!("{enter}:1"));
        let commands = format!("{old}{child}defer 7 8\n{old}");
        let (changed, draft) = reveal
            .rewrite(&commands, original, "界\r\nleave\rdefer 8 9\n\\bad(")
            .unwrap();
        let new = old.replace(
            "text $x$",
            "text 界\nnewline\ntext leave\nnewline\ntext defer 8 9\nnewline\ntext \\bad(",
        );
        assert_eq!(changed, format!("{new}{child}defer 7 8\n{new}"));
        let mut entries = [
            site(r.call.clone(), 0, 3..6),
            site(r.call.clone(), 0, 7..8),
            site(r.call.clone(), 0, 8..9),
            site(r.end..r.end + 3, 0, 30..33),
            site(0..r.end + 3, 0, 30..33),
        ];
        draft
            .target
            .restore(
                Path::new("main.yu"),
                &draft.source,
                None,
                &draft.replacement,
                &mut entries,
            )
            .unwrap();
        assert_eq!(
            entries.map(|e| &draft.source[e.source]),
            ["界", "l", "e", "後", &draft.source]
        );
        assert!(reveal.rewrite(&child, original, "a").is_err());
        let injected = old.replace("\nleave\n", "\ndefer 4 8\nleave\n");
        assert!(
            reveal
                .rewrite(&format!("{old}{injected}"), original, "a")
                .is_err()
        );
        assert!(
            reveal
                .rewrite(&old.replace("$x$", "$q$"), original, "a")
                .is_err()
        );
    }

    #[test]
    fn unfinished_place_edits_rewrite_only_the_in_flow_spelling() {
        let raw = r"\place(x=left+20, y=90, width=240, height=180){\curve()}";
        let original = format!("\\slide[図]{{\n{raw}\n\n後\n}}");
        let start = original.find(raw).unwrap();
        let end = start + raw.len();
        let reveal = Reveal {
            file: "main.yu".into(),
            start,
            end,
        };
        let (_, r) = replace(&original, start..end, true);
        let commands = format!(
            "slide-start\nparagraph\nenter embed:{}:{}\nink 0 0 0\nstyle 0 18\ntext {raw}\nleave\ndefer 7 8\nslide-end\n",
            r.call.start, r.call.end
        );
        let edited = r"\place(x=左+";
        let (changed, draft) = reveal.rewrite(&commands, &original, edited).unwrap();
        assert_eq!(changed, commands.replace(raw, edited));
        let left = edited.find('左').unwrap();
        let mut entries = [
            site(r.call.clone(), 1, left..left + 3),
            site(0..r.end + 6, 1, left..left + 3),
            site(r.end + 2..r.end + 5, 2, 0..3),
        ];
        draft
            .target
            .restore(
                Path::new("main.yu"),
                &draft.source,
                None,
                &draft.replacement,
                &mut entries,
            )
            .unwrap();
        assert_eq!(entries[0].kind, "spelling");
        assert_eq!(&draft.source[entries[0].source.clone()], "左");
        assert_eq!(&draft.source[entries[2].source.clone()], "後");
    }

    #[test]
    fn preserve_multiline_block_and_shift_following_bytes_after_erasure() {
        let original = "$$\nx\n$$後";
        let reveal = Reveal {
            file: "main.yu".into(),
            start: 0,
            end: 7,
        };
        let (_, r) = replace(original, 0..7, true);
        let commands = format!(
            "enter embed:2:{}\nink 0 0 0\nstyle 0 10\ntext $$\nnewline\ntext x\nnewline\ntext $$\nleave\nenter embed:{}:{}\nink 0 0 0\nstyle 0 10\ntext \nleave",
            r.call.end,
            r.call.end,
            r.end - 2
        );
        let (changed, draft) = reveal.rewrite(&commands, original, "").unwrap();
        assert_eq!(
            changed,
            commands.replace("text $$\nnewline\ntext x\nnewline\ntext $$", "text ")
        );
        let mut entries = [site(r.end..r.end + 3, 1, 0..3)];
        draft
            .target
            .restore(
                Path::new("main.yu"),
                &draft.source,
                None,
                &draft.replacement,
                &mut entries,
            )
            .unwrap();
        assert_eq!(entries[0].source, 0..3);
        assert_eq!(
            records("\r\nx\r"),
            "text \nnewline\ntext x\nnewline\ntext \n"
        );
    }
}
