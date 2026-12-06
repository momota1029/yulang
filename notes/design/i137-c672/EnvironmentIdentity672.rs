// Supplementary standalone source probe. No fresh Rust execution is claimed.
use std::{sync::Arc, error::Error};
use yu_syntax::{
    SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
    SyntaxEnvironmentKey, parse_file, scan_header,
};

fn main() -> Result<(), Box<dyn Error>> {
    let source: Arc<str> = Arc::from("my answer = (released).render (arg)\n");
    let header = Arc::new(scan_header(source.clone()));
    assert!(header.operators().is_empty());
    let imported = scan_header(Arc::<str>::from(
        "pub suffix (render) 70 = \\x -> x\n",
    ));
    assert_eq!(imported.operators().len(), 1);
    assert_eq!(imported.operators()[0].name(), "render");
    let slot = SyntaxDependencySlot::from_index(0).expect("slot 0");
    let label = SyntaxEnvironmentKey::from_fingerprint(672);
    let empty = Arc::new(
        SyntaxEnvironment::from_imported_headers(label, [], Arc::from([]))
            .expect("deliberately reused caller label, empty imports"),
    );
    let suffix = Arc::new(
        SyntaxEnvironment::from_imported_headers(
            label,
            [(slot, &imported)],
            Arc::from([SyntaxDependencyProvenance::new(
                Arc::from("control-suffix.yu"),
                SourceRevision::UNTRACKED,
            )]),
        )
        .expect("deliberately reused label, one valid imported header"),
    );
    let a = parse_file(source.clone(), header.clone(), empty.clone());
    let b = parse_file(source.clone(), header.clone(), suffix.clone());
    assert_eq!(a.source(), b.source());
    assert_eq!(a.syntax_environment(), b.syntax_environment());
    assert!(a.operators().definition("render").is_none());
    assert!(b.operators().definition("render").unwrap().suffix_left_binding_power().is_some());
    assert!(Arc::ptr_eq(a.selected_syntax_environment(), &empty));
    assert!(Arc::ptr_eq(b.selected_syntax_environment(), &suffix));
    assert!(!Arc::ptr_eq(a.selected_syntax_environment(), b.selected_syntax_environment()));
    assert!(a.owns_source_key(&a.clone().source_root().key()));
    assert!(!a.owns_source_key(&b.source_root().key()));
    // Fresh parse of exactly the same allocations and selected inputs.
    let repeated = parse_file(source, header, empty);
    assert!(!a.owns_source_key(&repeated.source_root().key()));
    println!("same bytes and caller key; different retained imports; distinct live parse brands");
    for (name, parsed) in [("empty", a), ("named-suffix", b), ("repeat", repeated)] {
        let recovery = parsed.try_structural_recoveries()
            .map_err(|err| std::io::Error::other(format!("projection unavailable: {err:?}")))?;
        println!("{name}: root {:?}; recoveries {recovery:?}", parsed.source_root().syntax());
    }
    Ok(())
}
