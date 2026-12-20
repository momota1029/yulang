//! The build host and runtime must import the same operators in the same
//! order. The testing module itself sees only the prelude.
use std::hash::{DefaultHasher, Hash, Hasher};
use yu_syntax::{
    HeaderInfo, SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot,
    SyntaxEnvironment, SyntaxEnvironmentBuildError, SyntaxEnvironmentKey,
};

pub(super) fn environment(
    text: &str,
    header: &HeaderInfo,
    testing: Option<(&str, &HeaderInfo)>,
) -> Result<SyntaxEnvironment, SyntaxEnvironmentBuildError> {
    let mut hash = DefaultHasher::new();
    text.hash(&mut hash);
    let mut headers = vec![(SyntaxDependencySlot::from_index(0).unwrap(), header)];
    let mut sources = vec![SyntaxDependencyProvenance::new(
        "prelude".into(),
        SourceRevision::UNTRACKED,
    )];
    if let Some((text, header)) = testing {
        text.hash(&mut hash);
        headers.push((SyntaxDependencySlot::from_index(1).unwrap(), header));
        sources.push(SyntaxDependencyProvenance::new(
            "std::testing".into(),
            SourceRevision::UNTRACKED,
        ));
    }
    SyntaxEnvironment::from_imported_headers(
        SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
        headers,
        sources.into(),
    )
}
