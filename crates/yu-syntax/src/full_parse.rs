use std::{cell::RefCell, collections::BTreeMap, sync::Arc};

use rowan::GreenNode;

use crate::{
    HeaderInfo, SourceText, SyntaxDiagnosticIdentity, SyntaxDiagnosticKind,
    operator_compilation::{
        ResolvedOperators, conflicting_local_operators, effective_full_parse_operators, resolve,
    },
    operator_table::OperatorTable,
    structural_diagnostic,
    syntax_diagnostic::SyntaxDiagnostic,
    syntax_environment::{SourceRevision, SyntaxEnvironment, SyntaxEnvironmentKey},
};

/// One recovery occurrence derived from the immutable CST.
///
/// This intentionally exposes only the facts needed by later compiler phases;
/// parser recovery records and CST mutation remain syntax-internal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructuralRecovery {
    kind: StructuralRecoveryKind,
    range: std::ops::Range<usize>,
    ordinal: u32,
    path: Box<[crate::SyntaxKind]>,
    direct_root_ordinal: Option<u32>,
}

impl StructuralRecovery {
    pub fn kind(&self) -> StructuralRecoveryKind {
        self.kind
    }

    pub fn range(&self) -> &std::ops::Range<usize> {
        &self.range
    }

    pub fn ordinal(&self) -> u32 {
        self.ordinal
    }

    pub fn path(&self) -> &[crate::SyntaxKind] {
        &self.path
    }

    pub fn direct_root_ordinal(&self) -> Option<u32> {
        self.direct_root_ordinal
    }
}

/// The CST-derived recovery class of a [`StructuralRecovery`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StructuralRecoveryKind {
    Missing,
    RawError,
    Invalid,
}

/// Immutable full-parse product for one source revision.
#[derive(Clone, Debug)]
pub struct ParsedFile {
    source: Arc<SourceText>,
    revision: SourceRevision,
    header: Arc<HeaderInfo>,
    local: ResolvedOperators,
    syntax: Arc<SyntaxEnvironment>,
    operators: Arc<OperatorTable>,
    green: GreenNode,
    green_lifetime: Arc<GreenLifetime>,
    parse_identity: Arc<()>,
}

const ITERATIVE_GREEN_DROP_DEPTH: usize = 512;

struct GreenLifetime {
    green: GreenNode,
    green_depth: usize,
    has_recovery: bool,
}

impl std::fmt::Debug for GreenLifetime {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("GreenLifetime")
            .field("green_depth", &self.green_depth)
            .finish_non_exhaustive()
    }
}

impl Drop for GreenLifetime {
    fn drop(&mut self) {
        if self.green_depth < ITERATIVE_GREEN_DROP_DEPTH {
            return;
        }
        let empty = GreenNode::new(
            crate::SyntaxKind::Root.into(),
            std::iter::empty::<rowan::NodeOrToken<rowan::GreenNode, rowan::GreenToken>>(),
        );
        let root = std::mem::replace(&mut self.green, empty);
        drop_green_iterative(root);
    }
}

fn drop_green_iterative(root: GreenNode) {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        pending.extend(node.children().filter_map(|child| match child {
            rowan::NodeOrToken::Node(child) => Some(child.to_owned()),
            rowan::NodeOrToken::Token(_) => None,
        }));
        drop(node);
    }
}

/// Exact immutable node identity within one parse product. Clones preserve the
/// parse brand and retain the green allocation, preventing allocation reuse.
#[derive(Clone)]
pub struct SourceNodeKey {
    green: GreenNode,
    start: rowan::TextSize,
    _green_lifetime: Arc<GreenLifetime>,
    parse: Arc<()>,
}

impl std::fmt::Debug for SourceNodeKey {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SourceNodeKey")
            .finish_non_exhaustive()
    }
}

impl PartialEq for SourceNodeKey {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.parse, &other.parse)
            && std::ptr::eq(&*self.green, &*other.green)
            && self.start == other.start
    }
}
impl Eq for SourceNodeKey {}
impl std::hash::Hash for SourceNodeKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&Arc::as_ptr(&self.parse), state);
        std::hash::Hash::hash(&(&*self.green as *const rowan::GreenNodeData), state);
        std::hash::Hash::hash(&self.start, state);
    }
}

/// A parse-owned node producer. Only root construction and descent mint keys;
/// arbitrary caller-supplied Rowan nodes cannot acquire a parse brand.
#[derive(Clone, Debug)]
pub struct SourceNode {
    node: crate::SyntaxNode,
    green_lifetime: Arc<GreenLifetime>,
    parse: Arc<()>,
}
impl SourceNode {
    pub fn syntax(&self) -> &crate::SyntaxNode {
        &self.node
    }
    pub fn key(&self) -> SourceNodeKey {
        SourceNodeKey {
            parse: self.parse.clone(),
            green: self.node.green().into_owned(),
            start: self.node.text_range().start(),
            _green_lifetime: self.green_lifetime.clone(),
        }
    }
    pub fn children(&self) -> impl Iterator<Item = Self> + '_ {
        self.node.children().map(|node| Self {
            parse: self.parse.clone(),
            node,
            green_lifetime: self.green_lifetime.clone(),
        })
    }
}

impl ParsedFile {
    /// Starts an exact node-identity walk belonging to this parse product.
    pub fn source_root(&self) -> SourceNode {
        SourceNode {
            parse: self.parse_identity.clone(),
            node: crate::SyntaxNode::new_root(self.green.clone()),
            green_lifetime: self.green_lifetime.clone(),
        }
    }
    pub fn owns_source_key(&self, key: &SourceNodeKey) -> bool {
        Arc::ptr_eq(&self.parse_identity, &key.parse)
    }

    pub fn source(&self) -> &SourceText {
        &self.source
    }

    pub fn revision(&self) -> SourceRevision {
        self.revision
    }

    pub fn header(&self) -> &HeaderInfo {
        &self.header
    }

    /// Local declarations with concrete binding powers in this environment.
    /// Invalid references are omitted and reported by syntax_diagnostics.
    pub fn resolved_operators(&self) -> &[crate::HeaderOperator] {
        &self.local.declarations
    }

    pub fn syntax_environment(&self) -> SyntaxEnvironmentKey {
        self.syntax.key()
    }

    /// The selected environment whose exact operator inputs parsed this tree.
    pub fn selected_syntax_environment(&self) -> &Arc<SyntaxEnvironment> {
        &self.syntax
    }

    /// The one effective operator table the parser used, retained for analysis.
    pub fn operators(&self) -> &OperatorTable {
        &self.operators
    }

    /// Returns the exact selected declaration site and, for imported sites,
    /// the dependency provenance that supplied the operator capability.
    pub fn operator_provenance(
        &self,
        spelling: &str,
        fixity: crate::OperatorFixity,
    ) -> Option<OperatorUseProvenance> {
        let declaration = self
            .operators
            .definition(spelling)?
            .declaration_site(fixity)?;
        let dependency = match declaration.origin() {
            crate::OperatorOrigin::Local => None,
            crate::OperatorOrigin::Imported(slot) => Some(self.syntax.dependency(slot)?.clone()),
        };
        Some(OperatorUseProvenance {
            declaration,
            dependency,
        })
    }

    pub fn green(&self) -> &GreenNode {
        &self.green
    }

    /// Collects final diagnostics from the retained CST and selected environment.
    /// Only recovery syntax or rejected operators need a preorder walk.
    pub fn syntax_diagnostics(&self) -> Result<Vec<SyntaxDiagnostic>, SyntaxDiagnosticError> {
        collect_syntax_diagnostics(self)
    }

    /// Projects recovery structure from the retained CST in interpreter order.
    ///
    /// Each call performs at most one walk. Consumers needing the facts for
    /// a phase should retain this returned projection instead of walking the CST.
    pub fn structural_recoveries(&self) -> Vec<StructuralRecovery> {
        self.try_structural_recoveries()
            .expect("structural recovery adapter preserves the legacy total contract")
    }

    /// Fallibly projects recovery structure for availability-aware compiler phases.
    pub fn try_structural_recoveries(
        &self,
    ) -> Result<Vec<StructuralRecovery>, StructuralProjectionError> {
        if !self.green_lifetime.has_recovery {
            return Ok(Vec::new());
        }
        let root = crate::SyntaxNode::new_root(self.green.clone());
        let occurrences = structural_diagnostic::try_collect(&root)
            .map_err(|error| match error {
                structural_diagnostic::StructuralProjectionError::OrdinalExhausted => {
                    StructuralProjectionError::OrdinalExhausted
                }
                structural_diagnostic::StructuralProjectionError::StructuralInvariant => {
                    StructuralProjectionError::StructuralInvariant
                }
            })?
            .into_iter()
            .map(|occurrence| StructuralRecovery {
                kind: match occurrence.kind() {
                    structural_diagnostic::StructuralKind::Missing => {
                        StructuralRecoveryKind::Missing
                    }
                    structural_diagnostic::StructuralKind::ErrorGroup => {
                        StructuralRecoveryKind::RawError
                    }
                    structural_diagnostic::StructuralKind::Invalid => {
                        StructuralRecoveryKind::Invalid
                    }
                },
                range: occurrence.range().clone(),
                ordinal: occurrence.ordinal(),
                path: occurrence.path().into(),
                direct_root_ordinal: occurrence.direct_root_ordinal(),
            })
            .collect();
        Ok(occurrences)
    }
}

/// The chosen operator declaration site plus its exact imported dependency,
/// when the selected fixity came from another source module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorUseProvenance {
    declaration: crate::OperatorDeclarationProvenance,
    dependency: Option<crate::SyntaxDependencyProvenance>,
}

impl OperatorUseProvenance {
    pub fn declaration(&self) -> &crate::OperatorDeclarationProvenance {
        &self.declaration
    }
    pub fn dependency(&self) -> Option<&crate::SyntaxDependencyProvenance> {
        self.dependency.as_ref()
    }
}

/// A structural recovery projection could not preserve its dense ordinal invariant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StructuralProjectionError {
    OrdinalExhausted,
    StructuralInvariant,
}

/// CST/environment analysis could not prove that every selected header fact
/// refers to exactly one complete full-CST `OperatorHeader` occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyntaxDiagnosticError {
    Structural(StructuralProjectionError),
    HeaderOperatorWithoutAcceptedSite,
    ConflictingHeaderMapping,
}

fn collect_syntax_diagnostics(
    parsed: &ParsedFile,
) -> Result<Vec<SyntaxDiagnostic>, SyntaxDiagnosticError> {
    enum Rejection<'a> {
        Conflict(crate::operator_compilation::RejectedOperatorFixity),
        Reference(
            &'a str,
            &'a std::ops::Range<usize>,
            crate::operator_compilation::ReferenceFailure,
        ),
    }
    let mut rejected = BTreeMap::new();
    for header in parsed.resolved_operators() {
        if parsed
            .operators
            .fixity_sites(header.name())
            .and_then(|sites| sites.site(header.fixity()))
            .is_none()
        {
            return Err(SyntaxDiagnosticError::HeaderOperatorWithoutAcceptedSite);
        }
    }
    for &(index, failure) in &parsed.local.failures {
        let op = &parsed.header.operators()[index];
        let (name, range) = op.binding_power().like().expect("failed infix reference");
        let key = (op.range().start, op.range().end);
        if rejected
            .insert(key, (Rejection::Reference(name, range, failure), 0u32))
            .is_some()
        {
            return Err(SyntaxDiagnosticError::ConflictingHeaderMapping);
        }
    }
    for conflict in conflicting_local_operators(&parsed.operators, parsed.resolved_operators()) {
        let key = (conflict.second_range.start, conflict.second_range.end);
        if rejected
            .insert(key, (Rejection::Conflict(conflict), 0u32))
            .is_some()
        {
            return Err(SyntaxDiagnosticError::ConflictingHeaderMapping);
        }
    }

    // A well-formed tree can still contain a rejected operator header.
    // Preserve all environment checks above and use the same ordered walk
    // for any conflicts, including mixed construction and recovery errors.
    if rejected.is_empty() && !parsed.green_lifetime.has_recovery {
        return Ok(Vec::new());
    }
    let root = crate::SyntaxNode::new_root(parsed.green.clone());
    let diagnostics = RefCell::new(Vec::new());
    let rejected = RefCell::new(rejected);
    structural_diagnostic::walk_with_node_entry(
        &root,
        &mut |node, occurrence_path, ordinal| {
            if node.kind() == crate::SyntaxKind::OperatorHeader {
                let range = (
                    usize::from(node.text_range().start()),
                    usize::from(node.text_range().end()),
                );
                if let Some((rejection, matches)) = rejected.borrow_mut().get_mut(&range) {
                    *matches = matches
                        .checked_add(1)
                        .ok_or(())
                        .expect("header occurrence count exhausted");
                    let identity = |kind| {
                        SyntaxDiagnosticIdentity::new(occurrence_path.into(), None, kind, ordinal)
                    };
                    diagnostics.borrow_mut().push(match rejection {
                        Rejection::Conflict(conflict) => {
                            SyntaxDiagnostic::conflicting_operator_fixity(
                                identity(SyntaxDiagnosticKind::ConflictingOperatorFixity),
                                conflict.clone(),
                            )
                        }
                        Rejection::Reference(name, range, failure) => {
                            SyntaxDiagnostic::invalid_infix_reference(
                                identity(SyntaxDiagnosticKind::InvalidInfixReference),
                                name,
                                (*range).clone(),
                                *failure,
                            )
                        }
                    });
                    return true;
                }
            }
            false
        },
        &mut |occurrence| {
            diagnostics
                .borrow_mut()
                .push(SyntaxDiagnostic::structural(occurrence))
        },
    )
    .map_err(|error| match error {
        structural_diagnostic::StructuralProjectionError::OrdinalExhausted => {
            StructuralProjectionError::OrdinalExhausted
        }
        structural_diagnostic::StructuralProjectionError::StructuralInvariant => {
            StructuralProjectionError::StructuralInvariant
        }
    })
    .map_err(SyntaxDiagnosticError::Structural)?;
    if rejected
        .into_inner()
        .into_values()
        .any(|(_, matches)| matches != 1)
    {
        return Err(SyntaxDiagnosticError::ConflictingHeaderMapping);
    }
    Ok(diagnostics.into_inner())
}

/// Parse a source with its discovered header and selected syntax environment.
pub fn parse_file(
    source: Arc<SourceText>,
    header: Arc<HeaderInfo>,
    syntax: Arc<SyntaxEnvironment>,
) -> ParsedFile {
    assert!(
        Arc::ptr_eq(&source, &header.source),
        "HeaderInfo must originate from the supplied source allocation"
    );
    // The accepted table is prepared once before the direct root loop. Duplicate
    // capabilities keep the first accepted site without replacing this parser
    // authority or mutating the table while parsing.
    // Without local declarations the imported table already contains
    // every accepted fixity, its matching tries and its original site.
    let local = resolve(&header, |name| {
        syntax.operators().get(name)?.fixities().infix()
    });
    let operators = if local.declarations.is_empty() {
        syntax.shared_operators()
    } else {
        Arc::new(
            effective_full_parse_operators(syntax.operators(), &local.declarations).expect(
                "complete header operators and validated imports never have empty spellings",
            ),
        )
    };
    let (green, green_depth, has_recovery) =
        crate::cursor::parse_root_with_depth(source.as_ref(), &operators);

    ParsedFile {
        source,
        revision: SourceRevision::UNTRACKED,
        header,
        local,
        syntax,
        operators,
        green_lifetime: Arc::new(GreenLifetime {
            green: green.clone(),
            green_depth,
            has_recovery,
        }),
        green,
        parse_identity: Arc::new(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        OperatorFixity, OperatorOrigin, SyntaxDependencyProvenance, SyntaxDependencySlot,
        operator_table::{BindingPower, OperatorDeclaration, OperatorFixities},
        structural_diagnostic::StructuralKind,
        syntax_diagnostic::SyntaxDiagnosticCause,
    };

    #[test]
    fn missing_indented_yumark_body_keeps_opener_and_insertion_distinct() {
        use crate::{ExpectedSyntax, GrammarSlotRole};
        for header in [
            r"\my compare h:",
            r"\proof:  ",
            r"\theorem:odd:",
            r"[図]:f:",
            "\\f\n{甲}:",
        ] {
            let text = format!("...\r\n{header}\r\n\r\n本文");
            let source: Arc<SourceText> = Arc::from(text.as_str());
            let parsed = parse_file(
                source.clone(),
                Arc::new(crate::scan_header(source)),
                Arc::new(SyntaxEnvironment::empty()),
            );
            let issues = parsed.syntax_diagnostics().unwrap();
            let [issue] = issues.as_slice() else {
                panic!("{header}: {issues:?}")
            };
            let SyntaxDiagnosticCause::Structural(s) = issue.cause() else {
                panic!()
            };
            let start = text.find("\r\n\r\n").unwrap() + 2;
            assert_eq!(issue.primary(), &(start..start), "{header}");
            let (command, insert) = s.missing_indented_body().unwrap();
            assert_eq!(&text[command], header.trim_end());
            assert_eq!(insert, start);
            assert_eq!(
                issue.identity().slot().unwrap().role(),
                GrammarSlotRole::Body
            );
            assert_eq!(s.expectations().unwrap(), [ExpectedSyntax::YumarkDocument]);
        }
    }

    #[test]
    fn source_node_keys_preserve_clone_brand_and_reject_reused_green_root() {
        let source: Arc<SourceText> = Arc::from("my x = 1");
        let parsed = parse_file(
            source.clone(),
            Arc::new(crate::scan_header(source)),
            Arc::new(SyntaxEnvironment::empty()),
        );
        let clone = parsed.clone();
        assert_eq!(parsed.source_root().key(), clone.source_root().key());
        let mut foreign = parsed.clone();
        foreign.parse_identity = Arc::new(());
        assert_eq!(
            parsed.source_root().syntax(),
            foreign.source_root().syntax()
        );
        assert_ne!(parsed.source_root().key(), foreign.source_root().key());
        assert!(!parsed.owns_source_key(&foreign.source_root().key()));
        let first = parsed.source_root().children().next().unwrap().key();
        let same = clone.source_root().children().next().unwrap().key();
        assert_eq!(first, same);
        fn send_sync<T: Send + Sync>() {}
        send_sync::<SourceNodeKey>();
        send_sync::<ParsedFile>();
    }

    #[test]
    fn recovery_presence_matches_full_structural_walk() {
        let mut clean = 0;
        let mut broken = 0;
        for text in [
            "my x = 1",
            "my x = ",
            "f(1,",
            "my x = [1,2]",
            "if true: else: 2",
            "my x = { ..a, ..b }",
            "...\n本文 $x$",
            "...\n本文 $x",
            "my s = '[閉じ忘れ",
            "my s = \"例\"",
        ] {
            let source: Arc<SourceText> = Arc::from(text);
            let parsed = parse_file(
                source.clone(),
                Arc::new(crate::scan_header(source)),
                Arc::new(SyntaxEnvironment::empty()),
            );
            let root = crate::SyntaxNode::new_root(parsed.green.clone());
            let all = structural_diagnostic::try_collect(&root).unwrap();
            assert_eq!(
                parsed.green_lifetime.has_recovery,
                !all.is_empty(),
                "{text}"
            );
            assert_eq!(parsed.structural_recoveries().len(), all.len(), "{text}");
            assert_eq!(
                parsed.syntax_diagnostics().unwrap().len(),
                all.len(),
                "{text}"
            );
            if all.is_empty() {
                clean += 1;
            } else {
                broken += 1;
            }
        }
        assert!(clean > 1 && broken > 1);
    }

    #[test]
    fn source_node_keys_expose_shared_zero_width_ambiguity() {
        let source: Arc<SourceText> = Arc::from("my f x = x");
        let mut parsed = parse_file(
            source.clone(),
            Arc::new(crate::scan_header(source)),
            Arc::new(SyntaxEnvironment::empty()),
        );
        let root = parsed.source_root();
        let leaf = root
            .syntax()
            .descendants()
            .find(|node| node.kind() == crate::SyntaxKind::IdentifierExpression)
            .unwrap();
        let green = leaf.green().into_owned();
        let empty = green.splice_children(0..green.children().count(), []);
        parsed.green = parsed.green.splice_children(
            0..parsed.green.children().count(),
            [empty.clone().into(), empty.into()],
        );
        let root = parsed.source_root();
        let children = root.children().collect::<Vec<_>>();
        assert_eq!(children.len(), 2);
        assert_eq!(children[0].key(), children[1].key());
    }

    #[test]
    fn public_parser_pair_preserves_headers_and_multiple_statements() {
        let source: Arc<SourceText> =
            Arc::from("use std::io\r\nprefix (?) 70 = 値\r\nmy x = 1; my y = 2\r\nx\r\n");
        let header = Arc::new(crate::scan_header(source.clone()));
        assert_eq!(header.imports().len(), 1);
        assert_eq!(header.operators().len(), 1);
        let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
        assert_eq!(parsed.green().to_string(), source.as_ref());
        assert!(
            parsed.syntax_diagnostics().unwrap().is_empty(),
            "{:?}",
            parsed.syntax_diagnostics()
        );
        let syntax = crate::SyntaxNode::new_root(parsed.green().clone());
        assert_eq!(
            syntax
                .children()
                .map(|node| node.kind())
                .collect::<Vec<_>>(),
            [
                crate::SyntaxKind::UseDeclaration,
                crate::SyntaxKind::OperatorHeader,
                crate::SyntaxKind::OperatorChain,
                crate::SyntaxKind::BindingStatement,
                crate::SyntaxKind::BindingStatement,
                crate::SyntaxKind::OperatorChain
            ]
        );
    }

    #[test]
    fn public_parser_accepts_empty_block_expression_without_recovery() {
        let source: Arc<SourceText> = Arc::from("my r = {;}");
        let header = Arc::new(crate::scan_header(source.clone()));
        let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
        assert_eq!(parsed.green().to_string(), source.as_ref());
        assert!(parsed.syntax_diagnostics().unwrap().is_empty());

        let syntax = crate::SyntaxNode::new_root(parsed.green().clone());
        let block = syntax
            .descendants()
            .find(|node| node.kind() == crate::SyntaxKind::BracedStatementBlockExpression)
            .expect("empty block expression");
        assert_eq!(block.to_string(), "{;}");
    }

    #[test]
    fn public_parser_promotes_root_doc_declaration_after_header_cutoff() {
        let source: Arc<SourceText> = Arc::from("-- document\nuse late\nmy value = 1\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.coverage().stop(), crate::HeaderStop::FirstNonHeader);
        assert!(header.imports().is_empty());

        let parsed = parse_file(
            Arc::clone(&source),
            header,
            Arc::new(SyntaxEnvironment::empty()),
        );
        assert_eq!(parsed.green().to_string(), source.as_ref());
        assert!(parsed.structural_recoveries().is_empty());
        let root = crate::SyntaxNode::new_root(parsed.green().clone());
        assert_eq!(
            root.children().map(|node| node.kind()).collect::<Vec<_>>(),
            [
                crate::SyntaxKind::DocCommentDeclaration,
                crate::SyntaxKind::UseDeclaration,
                crate::SyntaxKind::BindingStatement,
            ]
        );
    }

    #[test]
    fn only_local_operators_need_a_new_table() {
        let slot = SyntaxDependencySlot::from_index(0).unwrap();
        let origin = SyntaxDependencyProvenance::new("lib".into(), SourceRevision::UNTRACKED);
        let imports = OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
            "?",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
            slot,
            4..20,
        )])
        .unwrap();
        let syntax = Arc::new(
            SyntaxEnvironment::from_imported(
                SyntaxEnvironmentKey::from_fingerprint(7),
                Arc::new(imports),
                Arc::from([origin.clone()]),
            )
            .unwrap(),
        );
        let parse = |text: &str| {
            let source: Arc<SourceText> = text.into();
            parse_file(
                source.clone(),
                Arc::new(crate::scan_header(source)),
                syntax.clone(),
            )
        };
        let local = parse("prefix (?) 71 = value\nmy x = ?1");
        assert!(!std::ptr::eq(local.operators(), syntax.operators()));
        assert_eq!(local.syntax_diagnostics().unwrap().len(), 1);
        let file = parse("my x = ?1");
        assert!(std::ptr::eq(file.operators(), syntax.operators()));
        assert!(file.syntax_diagnostics().unwrap().is_empty());
        let site = file
            .operator_provenance("?", OperatorFixity::Prefix)
            .unwrap();
        assert_eq!(site.dependency(), Some(&origin));
    }

    #[test]
    fn public_parser_pair_preserves_imported_local_conflict_provenance_after_recovery() {
        let source: Arc<SourceText> =
            Arc::from("use a as\r\nprefix (?) 71 = value\r\nmy x = 1\r\n");
        let header = Arc::new(crate::scan_header(source.clone()));
        assert_eq!(header.operators().len(), 1);
        let dependency = SyntaxDependencySlot::from_index(0).unwrap();
        let provenance = SyntaxDependencyProvenance::new(
            Arc::from("dependency/operators"),
            SourceRevision::UNTRACKED,
        );
        let syntax = Arc::new(
            SyntaxEnvironment::from_imported(
                SyntaxEnvironmentKey::from_fingerprint(7),
                Arc::new(
                    OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
                        "?",
                        OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
                        dependency,
                        4..20,
                    )])
                    .unwrap(),
                ),
                Arc::from([provenance.clone()]),
            )
            .unwrap(),
        );
        let parsed = parse_file(source.clone(), header.clone(), syntax.clone());
        assert_eq!(parsed.green().to_string(), source.as_ref());
        assert_eq!(parsed.syntax_environment(), syntax.key());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [recovery, construction] = diagnostics.as_slice() else {
            panic!(
                "recovery followed by imported/local conflict: {:?}",
                diagnostics
            );
        };
        let SyntaxDiagnosticCause::Structural(recovery_record) = recovery.cause() else {
            panic!("header recovery precedes construction");
        };
        assert_eq!(recovery_record.kind(), StructuralKind::Missing);
        assert_eq!(recovery_record.range(), &(8..8));
        let SyntaxDiagnosticCause::ConflictingOperatorFixity(conflict) = construction.cause()
        else {
            panic!("imported/local conflict");
        };
        assert_eq!(conflict.spelling(), "?");
        assert_eq!(conflict.fixity(), OperatorFixity::Prefix);
        assert_eq!(
            conflict.first_origin(),
            OperatorOrigin::Imported(dependency)
        );
        assert_eq!(syntax.dependency(dependency), Some(&provenance));
        assert_eq!(conflict.first_range(), &(4..20));
        assert_eq!(conflict.second_origin(), OperatorOrigin::Local);
        assert_eq!(conflict.second_range(), header.operators()[0].range());
        assert!(recovery_record.ordinal() < 1);
    }

    #[test]
    fn public_parser_pair_keeps_header_fences_opaque_and_continues_after_body_recovery() {
        for body in [
            "'{\n```raw\n}\nuse hidden\n```\n}",
            "'{\n> ```yulang\n> \"```\"\n> ```\n}",
        ] {
            let source: Arc<SourceText> = Arc::from(format!(
                "prefix (!) 70 = {body}\nuse visible\nmy value = 1\n\"following\""
            ));
            let header = Arc::new(crate::scan_header(source.clone()));
            assert_eq!(header.operators().len(), 1, "{source}");
            assert_eq!(header.imports().len(), 1, "{source}");
            assert_eq!(header.imports()[0].path(), ["visible"], "{source}");
            let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
            assert_eq!(parsed.green().to_string(), source.as_ref());
            let diagnostics = parsed.syntax_diagnostics().unwrap();
            assert!(
                diagnostics.iter().any(|diagnostic| matches!(
                    diagnostic.cause(),
                    SyntaxDiagnosticCause::Structural(recovery)
                        if recovery.kind() == StructuralKind::ErrorGroup
                            && recovery.parent()
                                == crate::SyntaxKind::YmDoc
                )),
                "{source}: {diagnostics:?}"
            );
            let syntax = crate::SyntaxNode::new_root(parsed.green().clone());
            assert!(
                syntax
                    .children()
                    .any(|node| node.kind() == crate::SyntaxKind::UseDeclaration
                        && node.to_string() == "use visible"),
                "{source}"
            );
            assert!(
                syntax
                    .children()
                    .any(|node| node.kind() == crate::SyntaxKind::BindingStatement
                        && node.to_string() == "my value = 1"),
                "{source}"
            );
            assert_eq!(
                syntax.children().last().unwrap().to_string(),
                "\"following\""
            );
        }
    }

    #[test]
    fn public_parser_pair_derives_header_and_body_recoveries_from_the_cst() {
        let source: Arc<SourceText> = Arc::from(
            "prefix (?) 70 =\r\nuse a as\r\nuse good\r\nprefix (?) 71 = value\r\nmy x = 1\r\n",
        );
        let header = Arc::new(crate::scan_header(source.clone()));
        assert_eq!(header.imports().len(), 1);
        assert_eq!(header.imports()[0].path(), ["good"]);
        let parsed = parse_file(
            source.clone(),
            header.clone(),
            Arc::new(SyntaxEnvironment::empty()),
        );
        assert_eq!(parsed.green().to_string(), source.as_ref());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [body, alias, conflict] = diagnostics.as_slice() else {
            panic!("body, alias, then construction conflict: {:?}", diagnostics);
        };
        let SyntaxDiagnosticCause::Structural(body) = body.cause() else {
            panic!("body recovery")
        };
        assert_eq!(body.kind(), StructuralKind::Missing);
        let SyntaxDiagnosticCause::Structural(alias) = alias.cause() else {
            panic!("alias recovery")
        };
        assert_eq!(alias.kind(), StructuralKind::Missing);
        assert!(body.ordinal() < alias.ordinal());
        assert!(matches!(
            conflict.cause(),
            SyntaxDiagnosticCause::ConflictingOperatorFixity(_)
        ));
    }

    #[test]
    fn public_parser_pair_retains_binding_selector_and_initial_layout() {
        for word in ["use", "prefix", "infix", "suffix", "nullfix", "lazy"] {
            let source: Arc<SourceText> = Arc::from(format!("my {word} = 値\r\nuse later"));
            let header = Arc::new(crate::scan_header(source.clone()));
            assert!(header.imports().is_empty());
            assert!(header.operators().is_empty());
            let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
            assert_eq!(parsed.green().to_string(), source.as_ref());
            assert!(
                parsed.syntax_diagnostics().unwrap().is_empty(),
                "{:?}",
                parsed.syntax_diagnostics()
            );
        }
        let source: Arc<SourceText> = Arc::from("  use a");
        let header = Arc::new(crate::scan_header(source.clone()));
        assert!(header.imports().is_empty());
        let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
        assert_eq!(parsed.green().to_string(), source.as_ref());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        assert_eq!(diagnostics.len(), 1);
        let SyntaxDiagnosticCause::Structural(record) = diagnostics[0].cause() else {
            panic!("initial layout recovery")
        };
        assert_eq!(record.kind(), StructuralKind::ErrorGroup);
        assert_eq!(record.range(), &(2..7));
    }

    #[test]
    fn header_source_identity_accepts_shared_allocation_and_cloned_header() {
        let source: Arc<SourceText> = Arc::from("let x = 1");
        let header = crate::scan_header(source.clone());
        for header in [header.clone(), header] {
            let parsed = parse_file(
                source.clone(),
                Arc::new(header),
                Arc::new(SyntaxEnvironment::default()),
            );
            assert_eq!(parsed.source.as_ref(), source.as_ref());
        }
    }

    #[test]
    fn header_source_identity_rejects_distinct_snapshots() {
        let source: Arc<SourceText> = Arc::from("let x = 1");
        let header = Arc::new(crate::scan_header(source.clone()));
        for text in ["let x = 1", "let y = 2"] {
            let other: Arc<SourceText> = Arc::from(text);
            assert!(!Arc::ptr_eq(&source, &other));
            assert_eq!(*header, crate::scan_header(other.clone()));
            assert!(
                std::panic::catch_unwind(|| {
                    parse_file(
                        other,
                        header.clone(),
                        Arc::new(SyntaxEnvironment::default()),
                    )
                })
                .is_err()
            );
        }
    }

    #[test]
    fn parse_file_keeps_the_first_local_fixity_and_reports_the_rejected_site() {
        let source: Arc<SourceText> =
            Arc::from("infix (<+>) 40 41 = left\ninfix (<+>) 42 43 = right\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));

        assert_eq!(header.operators().len(), 2);
        let parsed = parse_file(
            Arc::clone(&source),
            Arc::clone(&header),
            Arc::new(SyntaxEnvironment::empty()),
        );

        assert_eq!(parsed.green().to_string(), source.as_ref());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("the duplicate fixity must be diagnosed");
        };
        assert_eq!(diagnostic.primary(), header.operators()[1].range());
        let SyntaxDiagnosticCause::ConflictingOperatorFixity(conflict) = diagnostic.cause() else {
            panic!("operator construction must not masquerade as CST recovery");
        };
        assert_eq!(conflict.spelling(), "<+>");
        assert_eq!(conflict.fixity(), OperatorFixity::Infix);
        assert_eq!(conflict.first_origin(), OperatorOrigin::Local);
        assert_eq!(conflict.second_origin(), OperatorOrigin::Local);
        assert_eq!(conflict.first_range(), header.operators()[0].range());
        assert_eq!(conflict.second_range(), header.operators()[1].range());
    }

    #[test]
    fn parse_file_emits_construction_and_recovery_in_cst_preorder() {
        // Root expressions are admitted by the public-cutover amendment;
        // an unclaimed close exercises a genuine root recovery.
        let source: Arc<SourceText> =
            Arc::from("infix (<+>) 40 41 = left\ninfix (<+>) 42 43 = right\n]\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        let parsed = parse_file(
            Arc::clone(&source),
            header,
            Arc::new(SyntaxEnvironment::empty()),
        );

        assert_eq!(parsed.green().to_string(), source.as_ref());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [conflict, recovery] = diagnostics.as_slice() else {
            panic!("the duplicate fixity and root recovery must both be diagnosed");
        };
        assert!(matches!(
            conflict.cause(),
            SyntaxDiagnosticCause::ConflictingOperatorFixity(_)
        ));
        let SyntaxDiagnosticCause::Structural(recovery) = recovery.cause() else {
            panic!("root raw CST Error follows the enclosing conflicting header");
        };
        assert_eq!(recovery.kind(), StructuralKind::ErrorGroup);
        assert_eq!(recovery.range(), &(source.len() - 2..source.len() - 1));
    }

    #[test]
    fn conflicting_operator_header_precedes_its_nested_recovery() {
        let source: Arc<SourceText> = Arc::from("prefix (!) 70 = left\nprefix @ (!) 71 = right\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.operators().len(), 2);
        let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));

        assert_eq!(parsed.green().to_string(), source.as_ref());
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [conflict, recovery] = diagnostics.as_slice() else {
            panic!("complete conflicting header and its child recovery: {diagnostics:?}");
        };
        assert!(matches!(
            conflict.cause(),
            SyntaxDiagnosticCause::ConflictingOperatorFixity(_)
        ));
        let SyntaxDiagnosticCause::Structural(recovery) = recovery.cause() else {
            panic!("the child Error follows its enclosing header conflict");
        };
        assert_eq!(recovery.kind(), StructuralKind::ErrorGroup);
        assert!(conflict.identity().ordinal() < recovery.identity().ordinal());
        assert!(
            recovery
                .identity()
                .occurrence_path()
                .starts_with(conflict.identity().occurrence_path()),
            "the recovery belongs to the conflicting OperatorHeader"
        );
    }

    #[test]
    fn retained_operator_table_is_the_one_analysis_reads() {
        // Equal binding powers do not admit a second declaration, so the first
        // local site wins and the retained table keeps exactly that site.
        let source: Arc<SourceText> =
            Arc::from("infix (<+>) 40 41 = left\ninfix (<+>) 40 41 = right\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.operators().len(), 2);
        let parsed = parse_file(
            Arc::clone(&source),
            Arc::clone(&header),
            Arc::new(SyntaxEnvironment::empty()),
        );

        let site = parsed
            .operators()
            .fixity_sites("<+>")
            .and_then(|sites| sites.site(OperatorFixity::Infix))
            .expect("accepted infix site");
        assert_eq!(site.origin(), OperatorOrigin::Local);
        assert_eq!(site.range(), header.operators()[0].range());

        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one rejected duplicate: {:?}", diagnostics);
        };
        let SyntaxDiagnosticCause::ConflictingOperatorFixity(conflict) = diagnostic.cause() else {
            panic!("duplicate fixity must not masquerade as CST recovery");
        };
        assert_eq!(conflict.first_range(), site.range());
        assert_eq!(conflict.first_range(), header.operators()[0].range());
        assert_eq!(conflict.second_range(), header.operators()[1].range());
    }

    #[test]
    fn retained_operator_table_keeps_the_imported_site_for_a_local_duplicate() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let source: Arc<SourceText> = Arc::from("prefix (?) 71 = value\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.operators().len(), 1);
        let syntax = Arc::new(
            SyntaxEnvironment::from_imported(
                SyntaxEnvironmentKey::from_fingerprint(9),
                Arc::new(
                    OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
                        "?",
                        OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
                        dependency,
                        4..20,
                    )])
                    .unwrap(),
                ),
                Arc::from([SyntaxDependencyProvenance::new(
                    Arc::from("dependency/operators"),
                    SourceRevision::UNTRACKED,
                )]),
            )
            .expect("validated imported environment"),
        );
        let parsed = parse_file(Arc::clone(&source), Arc::clone(&header), syntax);

        let site = parsed
            .operators()
            .fixity_sites("?")
            .and_then(|sites| sites.site(OperatorFixity::Prefix))
            .expect("accepted prefix site");
        assert_eq!(site.origin(), OperatorOrigin::Imported(dependency));
        assert_eq!(site.range(), &(4..20));

        let diagnostics = parsed.syntax_diagnostics().unwrap();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one rejected local duplicate: {:?}", diagnostics);
        };
        let SyntaxDiagnosticCause::ConflictingOperatorFixity(conflict) = diagnostic.cause() else {
            panic!("imported/local duplicate must not masquerade as CST recovery");
        };
        assert_eq!(conflict.first_range(), site.range());
        assert_eq!(conflict.second_range(), header.operators()[0].range());
    }

    #[test]
    fn retained_operator_table_keeps_mixed_fixities_for_one_spelling() {
        let source: Arc<SourceText> = Arc::from("prefix (?) 70 = a\nsuffix (?) 71 = b\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.operators().len(), 2, "{:?}", header.operators());
        let parsed = parse_file(
            Arc::clone(&source),
            Arc::clone(&header),
            Arc::new(SyntaxEnvironment::empty()),
        );

        let sites = parsed
            .operators()
            .fixity_sites("?")
            .expect("accepted spelling");
        assert_eq!(
            sites
                .site(OperatorFixity::Prefix)
                .map(|site| site.range().clone()),
            Some(header.operators()[0].range().clone())
        );
        assert_eq!(
            sites
                .site(OperatorFixity::Suffix)
                .map(|site| site.range().clone()),
            Some(header.operators()[1].range().clone())
        );
        assert!(
            parsed.syntax_diagnostics().unwrap().is_empty(),
            "{:?}",
            parsed.syntax_diagnostics()
        );
    }

    #[test]
    fn retained_operator_table_reports_every_rejected_duplicate_in_source_order() {
        let source: Arc<SourceText> =
            Arc::from("infix (<+>) 40 41 = a\ninfix (<+>) 41 42 = b\ninfix (<+>) 43 44 = c\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert_eq!(header.operators().len(), 3);
        let parsed = parse_file(
            Arc::clone(&source),
            Arc::clone(&header),
            Arc::new(SyntaxEnvironment::empty()),
        );

        let conflicts = parsed
            .syntax_diagnostics()
            .unwrap()
            .iter()
            .map(|diagnostic| match diagnostic.cause() {
                SyntaxDiagnosticCause::ConflictingOperatorFixity(conflict) => conflict.clone(),
                other => panic!("unexpected cause: {other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(conflicts.len(), 2);
        assert_eq!(conflicts[0].first_range(), header.operators()[0].range());
        assert_eq!(conflicts[0].second_range(), header.operators()[1].range());
        assert_eq!(conflicts[1].first_range(), header.operators()[0].range());
        assert_eq!(conflicts[1].second_range(), header.operators()[2].range());
        assert!(
            parsed
                .syntax_diagnostics()
                .unwrap()
                .windows(2)
                .all(|pair| pair[0].primary().start <= pair[1].primary().start),
            "conflicts preserve CST/source order"
        );
    }

    #[test]
    fn retained_operator_table_excludes_operators_after_the_header_cutoff() {
        let source: Arc<SourceText> = Arc::from("my x = 1\nprefix (?) 70 = value\n");
        let header = Arc::new(crate::scan_header(Arc::clone(&source)));
        assert!(header.operators().is_empty());
        let parsed = parse_file(
            Arc::clone(&source),
            Arc::clone(&header),
            Arc::new(SyntaxEnvironment::empty()),
        );
        assert!(parsed.operators().fixity_sites("?").is_none());
        assert!(
            parsed.syntax_diagnostics().unwrap().is_empty(),
            "{:?}",
            parsed.syntax_diagnostics()
        );
    }
}
