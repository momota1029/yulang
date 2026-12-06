#[allow(dead_code)]
mod harness {
    include!("../main.rs");

    fn dump(node: &SyntaxNode, depth: usize, window: &Range<usize>) {
        let indent = "  ".repeat(depth);
        println!("{indent}{:?} {:?}", node.kind(), range(node));
        if !physical_interference(window, &range(node)) {
            return;
        }
        for element in node.children_with_tokens() {
            if let Some(child) = element.as_node() {
                dump(child, depth + 1, window);
            } else if let Some(token) = element.as_token() {
                println!("{indent}  {:?} {:?} {:?}", token.kind(), token.text_range(), token.text());
            }
        }
    }

    fn record(label: &str, source: Arc<str>, environment: Arc<SyntaxEnvironment>) -> bool {
        let window = terminal_window(&source);
        let parsed = parse_file(Arc::clone(&source), Arc::new(scan_header(Arc::clone(&source))), environment);
        let root = parsed.source_root();
        let header = parsed.header();
        println!(
            "\n=== {label} ===\nwindow={window:?} header={:?} stop={:?} imports={} local={:?} plus={} render={}",
            header.coverage().range(), header.coverage().stop(), header.imports().len(),
            header.operators().iter().map(|op| op.name()).collect::<Vec<_>>(),
            parsed.operators().definition("+").is_some(),
            parsed.operators().definition("render").is_some(),
        );
        println!("Root {:?}", range(root.syntax()));
        let mut owner = None;
        for (index, node) in root.children().enumerate() {
            let node = node.syntax();
            if is_marked_binding(node, window.start) {
                owner = Some(u32::try_from(index).unwrap());
                println!("marked root[{index}]: {:?}", owner_children(node, &window));
            }
            print!("root[{index}] ");
            dump(node, 0, &window);
        }
        for token in root.syntax().children_with_tokens().filter_map(|e| e.into_token()) {
            let r = token.text_range();
            if physical_interference(&window, &(usize::from(r.start())..usize::from(r.end()))) {
                println!("root token {:?} {:?} {:?}", token.kind(), r, token.text());
            }
        }
        match parsed.try_structural_recoveries() {
            Ok(recoveries) => {
                println!("projection OK: {} total recoveries", recoveries.len());
                for recovery in recoveries {
                    let recovery_range = recovery.range();
                    println!(
                        "same_owner={} touches_window={} zero_at_window_edge={} {recovery:?}",
                        owner.is_some() && recovery.direct_root_ordinal() == owner,
                        physical_interference(&window, recovery_range),
                        recovery_range.is_empty()
                            && (recovery_range.start == window.start || recovery_range.start == window.end),
                    );
                }
                if label == "distinct-owners.yu" {
                    println!("weak_c651_pair={}", weak_c651_pair(&parsed, &window));
                }
                true
            }
            Err(error) => {
                println!("projection ERROR: {error:?}");
                false
            }
        }
    }

    pub fn run() -> std::process::ExitCode {
        let args: Vec<_> = env::args_os().skip(1).collect();
        let [old, extra, variants] = args.as_slice() else {
            panic!("pass C661, C662 and added variant directories");
        };
        let load = |dir: &std::ffi::OsStr, name: &str| -> Arc<str> {
            fs::read_to_string(Path::new(dir).join(name)).unwrap().into()
        };
        let empty = Arc::new(SyntaxEnvironment::empty());
        let mut ok = true;
        for name in ["entry.yu", "no-call.yu", "utf8-prefix.yu", "unselectable.yu",
            "extra-space.yu", "line-comment.yu", "open-block-comment.yu", "reserved-argument.yu",
            "field-entry.yu", "companion-entry.yu"] {
            ok &= record(name, load(old, name), Arc::clone(&empty));
        }
        for name in ["early-operator.yu", "late-operator.yu", "comment-modifier.yu", "field-if.yu",
            "field-if-with-reserved-argument.yu", "distinct-owners.yu", "quoted-punctuation.yu"] {
            ok &= record(name, load(extra, name), Arc::clone(&empty));
        }
        ok &= record("early-render-suffix.yu", load(variants, "early-render-suffix.yu"), empty);
        let imported_header = scan_header(load(variants, "external-plus-header.yu"));
        let slot = SyntaxDependencySlot::from_index(0).expect("first slot");
        let origin = SyntaxDependencyProvenance::new(Arc::from("control.yu"), SourceRevision::UNTRACKED);
        let environment = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(662),
            [(slot, &imported_header)], Arc::from([origin]),
        ).expect("controlled imported header");
        ok &= record("entry.yu + external header", load(old, "entry.yu"), Arc::new(environment));
        if ok { std::process::ExitCode::SUCCESS } else { std::process::ExitCode::FAILURE }
    }
}

fn main() -> std::process::ExitCode {
    harness::run()
}
