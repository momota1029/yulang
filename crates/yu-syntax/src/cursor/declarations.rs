//! Storage experiment only. Feed the same grammar a different sink. Even
//! after an edit, parse the entire input before sharing immutable blocks.
//! No parser decision or semantic result is reused here.
use super::{OperatorTable, Recover, SyntaxOutput, SyntaxOutputCheckpoint};
use crate::{SyntaxKind as K, SyntaxNode};
use rowan::{NodeOrToken, SyntaxKind};
use std::{ops::Range, sync::Arc};

struct File<'a> {
    source: &'a str,
    blocks: Vec<Block>,
    max_depth: usize,
    has_recovery: bool,
}

// One direct root child, including interstitial tokens. A moved declaration
// needs a new base but no edits to its descendants. Occurrence identity is
// local to the revision and block ordinal, never the address of the array.
struct Block {
    base: u32,
    root: Entry,
    rows: Arc<[Entry]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    kind: SyntaxKind,
    token: bool,
    bytes: Range<u32>,
    children: Range<u32>,
}

impl<'a> File<'a> {
    fn parse(source: &'a str, operators: &OperatorTable, old: Option<&File<'_>>) -> Self {
        // Mirror cursor::parse_root_with_depth, including unmatched closers.
        let _nesting = crate::nesting::Guard::enter();
        let mut remaining = source;
        let mut recover = Recover::new(operators);
        recover.unmatched = Some(crate::lexical::unmatched::UnmatchedOpeners::scan(
            source, operators,
        ));
        let mut output = Output::default();
        output.start_node(K::Root.into());
        crate::root_statement::parse_root_statements(
            source.len(),
            &mut remaining,
            &mut recover,
            &mut output,
        );
        output.finish_node();
        output.finish(source, old)
    }

    fn text(&self, block: &Block) -> &str {
        &self.source[block.base as usize..(block.base + block.root.bytes.end) as usize]
    }
}

// While a node is open, its children are the pending suffix at its
// checkpoint. Closing it appends that suffix in source order as a single
// indexed row. A retroactive wrapper takes exactly the same path.
#[derive(Default)]
struct Output {
    parents: Vec<(SyntaxKind, usize)>,
    pending: Vec<Entry>,
    rows: Vec<Entry>,
    offset: u32,
    max_depth: usize,
    has_recovery: bool,
}

impl SyntaxOutput for Output {
    fn start_node(&mut self, kind: SyntaxKind) {
        self.parents.push((kind, self.pending.len()));
        self.max_depth = self.max_depth.max(self.parents.len());
    }

    fn checkpoint(&mut self) -> SyntaxOutputCheckpoint {
        SyntaxOutputCheckpoint::new(self.pending.len())
    }

    fn start_node_at(&mut self, point: &SyntaxOutputCheckpoint, kind: SyntaxKind) {
        let first = *point.downcast_ref::<usize>().unwrap();
        assert!((self.parents.last().unwrap().1..=self.pending.len()).contains(&first));
        self.parents.push((kind, first));
        self.max_depth = self.max_depth.max(self.parents.len());
    }

    fn token(&mut self, kind: SyntaxKind, text: &str) {
        self.has_recovery |= kind == K::Error.into();
        let start = self.offset;
        self.offset = start
            .checked_add(u32::try_from(text.len()).unwrap())
            .unwrap();
        let at = u32::try_from(self.rows.len()).unwrap();
        self.pending.push(Entry {
            kind,
            token: true,
            bytes: start..self.offset,
            children: at..at,
        });
    }

    fn finish_node(&mut self) {
        let (kind, first) = self.parents.pop().unwrap();
        self.has_recovery |= kind == K::Error.into()
            || kind == K::Missing.into()
            || kind == K::Invalid.into()
            || kind == K::NestingTooDeep.into();
        if self.parents.is_empty() {
            assert_eq!((kind, first), (K::Root.into(), 0));
            return;
        }
        let start = self
            .pending
            .get(first)
            .map_or(self.offset, |e| e.bytes.start);
        let at = u32::try_from(self.rows.len()).unwrap();
        self.rows.extend(self.pending.drain(first..));
        self.pending.push(Entry {
            kind,
            token: false,
            bytes: start..self.offset,
            children: at..u32::try_from(self.rows.len()).unwrap(),
        });
    }
}

impl Output {
    fn finish<'a>(mut self, source: &'a str, old: Option<&File<'_>>) -> File<'a> {
        assert!(self.parents.is_empty());
        assert_eq!(source.len(), self.offset as usize);
        let count = self.pending.len();
        let mut blocks = Vec::with_capacity(count);
        let mut first = 0;
        // Descendants of each root child form one contiguous interval,
        // ending with its own direct children. Empty nodes own no rows.
        for (i, mut root) in self.pending.into_iter().enumerate() {
            let base = root.bytes.start;
            let end = root.children.end;
            let rows = &mut self.rows[first as usize..end as usize];
            let text = &source[base as usize..root.bytes.end as usize];
            for e in rows.iter_mut().chain(std::iter::once(&mut root)) {
                e.bytes = e.bytes.start - base..e.bytes.end - base;
                e.children = e.children.start - first..e.children.end - first;
            }
            first = end;
            // Try matching from either end, so inserting a declaration
            // preserves the suffix. Check both bytes and grammar output.
            let shared = old.and_then(|file| {
                let tail = file.blocks.len().checked_sub(count - i);
                [Some(i), tail].into_iter().flatten().find_map(|j| {
                    let b = file.blocks.get(j)?;
                    (b.root == root && file.text(b) == text && b.rows.as_ref() == &*rows)
                        .then(|| b.rows.clone())
                })
            });
            let rows = shared.unwrap_or_else(|| {
                if rows.is_empty() {
                    Arc::default()
                } else {
                    Arc::from(&*rows)
                }
            });
            blocks.push(Block { base, root, rows });
        }
        assert_eq!(first as usize, self.rows.len());
        File {
            source,
            blocks,
            max_depth: self.max_depth,
            has_recovery: self.has_recovery,
        }
    }
}

// Compare each occurrence, including empty recovery nodes and raw error
// tokens which can have the same kind as their enclosing node.
fn check(file: &File<'_>, parsed: &crate::ParsedFile) {
    let (_, depth, recovery) = super::parse_root_with_depth(file.source, parsed.operators());
    assert_eq!((file.max_depth, file.has_recovery), (depth, recovery));
    let root = SyntaxNode::new_root(parsed.green().clone());
    assert_eq!(root.kind(), K::Root);
    assert_eq!(root.text(), file.source);
    let mut parts = root.children_with_tokens();
    for block in &file.blocks {
        let mut todo = vec![(&block.root, parts.next().unwrap())];
        let mut count = 0;
        while let Some((e, actual)) = todo.pop() {
            count += 1;
            let span = actual.text_range();
            assert_eq!(e.kind, actual.kind().into());
            assert_eq!(block.base + e.bytes.start, u32::from(span.start()));
            assert_eq!(block.base + e.bytes.end, u32::from(span.end()));
            match actual {
                NodeOrToken::Node(n) => {
                    assert!(!e.token);
                    let mut children = n.children_with_tokens();
                    for j in e.children.clone() {
                        todo.push((&block.rows[j as usize], children.next().unwrap()));
                    }
                    assert!(children.next().is_none());
                }
                NodeOrToken::Token(t) => {
                    assert!(e.token && e.children.is_empty());
                    let text = &file.text(block)[e.bytes.start as usize..e.bytes.end as usize];
                    assert_eq!(text, t.text());
                }
            }
        }
        assert_eq!(count, block.rows.len() + 1);
    }
    assert!(parts.next().is_none());
}

fn reference(text: &str, syntax: &Arc<crate::SyntaxEnvironment>) -> crate::ParsedFile {
    let text: Arc<str> = text.into();
    let header = Arc::new(crate::scan_header(text.clone()));
    crate::parse_file(text, header, syntax.clone())
}

#[test]
fn direct_output_matches_ordered_cst_and_zero_width_recovery() {
    let syntax = Arc::new(crate::SyntaxEnvironment::empty());

    for source in [
        "",
        "// comment\r\nmy x = \"例\"\r\nmy f x = x\r\n",
        "infix (<+>) 40 41 = left\nmy t = a <+> b",
        "my x = ",
        "f(1,",
        "\"%{ // trailing",
        "]\n",
        "...\n本文 $x$ と \\name;\n",
        "...\n本文 $x",
    ] {
        let parsed = reference(source, &syntax);
        let file = File::parse(source, parsed.operators(), None);
        check(&file, &parsed);
    }
}

#[test]
fn changed_bytes_share_unchanged_arrays_and_rebase_the_suffix() {
    let syntax = Arc::new(crate::SyntaxEnvironment::empty());
    let before = "my a = 1\nmy b = 2\nmy c = \"あ\"\nmy d =";
    let after = "my a = 1\nmy b = 3\nmy added = \"日本語\"\nmy c = \"あ\"\nmy d =";
    let a = reference(before, &syntax);
    let b = reference(after, &syntax);
    let old = File::parse(before, a.operators(), None);
    let new = File::parse(after, b.operators(), Some(&old));
    check(&old, &a);
    check(&new, &b);
    fn bindings<'a>(file: &'a File<'_>) -> Vec<&'a Block> {
        file.blocks
            .iter()
            .filter(|b| b.root.kind == K::BindingStatement.into())
            .collect()
    }
    let (left, right) = (bindings(&old), bindings(&new));
    assert_eq!((left.len(), right.len()), (4, 5));
    assert!(Arc::ptr_eq(&left[0].rows, &right[0].rows));
    assert!(!Arc::ptr_eq(&left[1].rows, &right[1].rows));
    assert!(Arc::ptr_eq(&left[2].rows, &right[3].rows));
    assert!(left[2].base < right[3].base);
    // The missing initializer stays in its block, even at the shifted EOF.
    assert!(Arc::ptr_eq(&left[3].rows, &right[4].rows));
    assert!(
        right[4]
            .rows
            .iter()
            .any(|e| e.kind == K::Missing.into() && e.bytes.is_empty())
    );
}

#[test]
fn identical_text_with_different_operator_syntax_does_not_share_rows() {
    let syntax = Arc::new(crate::SyntaxEnvironment::empty());
    let before = "infix (<+>) 40 41 = left\nmy t = a <+> b";
    let after = "prefix (<+>) 40 = right\nmy t = a <+> b";
    let a = reference(before, &syntax);
    let b = reference(after, &syntax);
    let old = File::parse(before, a.operators(), None);
    let new = File::parse(after, b.operators(), Some(&old));
    check(&old, &a);
    check(&new, &b);
    let left = old.blocks.last().unwrap();
    let right = new.blocks.last().unwrap();
    assert_eq!(old.text(left), new.text(right));
    assert_ne!(left.rows, right.rows);
}

#[test]
#[ignore = "paired root construction experiment, release only"]
fn paired_roots() {
    use crate::{
        SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
        SyntaxEnvironmentKey,
    };
    use std::fmt::Write;
    let prelude = crate::scan_header(include_str!("../../../../lib/std/prelude.yu").into());
    let testing = crate::scan_header(include_str!("../../../../lib/std/testing.yu").into());
    let syntax = Arc::new(
        SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(1),
            [
                SyntaxDependencySlot::from_index(0).unwrap(),
                SyntaxDependencySlot::from_index(1).unwrap(),
            ]
            .into_iter()
            .zip([&prelude, &testing]),
            ["prelude", "std::testing"]
                .map(|name| SyntaxDependencyProvenance::new(name.into(), SourceRevision::UNTRACKED))
                .into(),
        )
        .unwrap(),
    );
    let source = include_str!("../../../../lib/std/stats/methods.yu");
    let changed = source.replacen("pub role ", "my inserted = 1\npub role ", 1);
    pair("methods", source, &changed, &syntax);
    let mut functions = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(functions, "our f{i} x = leaf x").unwrap();
    }
    functions.push_str("say (f1022 0)");
    let added = format!("our extra y = false\n{functions}");
    pair("functions", &functions, &added, &syntax);
}

fn pair(label: &str, source: &str, changed: &str, syntax: &Arc<crate::SyntaxEnvironment>) {
    use std::{hint::black_box, time::Instant};
    assert_ne!(source, changed);
    let parsed = reference(source, syntax);
    let base = File::parse(source, parsed.operators(), None);
    for (mode, text, old) in [("fresh", source, None), ("edit", changed, Some(&base))] {
        let expected = reference(text, syntax);
        assert!(expected.syntax_diagnostics().unwrap().is_empty());
        let ops = expected.operators();
        let file = File::parse(text, ops, old);
        check(&file, &expected);
        let shared = file
            .blocks
            .iter()
            .filter(|b| !b.rows.is_empty() && Arc::strong_count(&b.rows) > 1)
            .count();
        println!(
            "{label} {mode} bytes={} blocks={} shared={shared}",
            text.len(),
            file.blocks.len()
        );
        assert_eq!(shared > 0, old.is_some());
        drop(file);
        // Both arms include the full grammar, unmatched-delimiter scan,
        // storage construction and drop. Exclude operator setup, diagnostics,
        // correctness checks and source loading. The insertion changes the
        // declaration count, outside the editor's single-token shortcut.
        // Sample zero is warm-up. All elapsed times are in nanoseconds.
        for round in 0..=3 {
            for position in 0..2 {
                let rowan = (round + position) % 2 == 0;
                let start = Instant::now();
                if rowan {
                    drop(black_box(super::parse_root_with_depth(text, ops)));
                } else {
                    drop(black_box(File::parse(text, ops, old)));
                }
                let elapsed = start.elapsed().as_nanos();
                let method = if rowan { "rowan" } else { "blocks" };
                println!("{label} {mode} {round} {position} {method} {elapsed}");
            }
        }
    }
}
