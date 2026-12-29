//! Selected imported syntax inputs and their dependency provenance.

use std::{ops::Range, sync::Arc};

use crate::{
    HeaderInfo, HeaderOperator, OperatorFixity, Visibility,
    operator_compilation::{imported_from_header_operator, resolve, seed_imported},
    operator_table::{
        OperatorOrigin, OperatorTable, OperatorTableBuildError, OperatorTableBuilder,
    },
};

/// Syntax facts selected for one full parse.
#[derive(Clone, Debug)]
pub struct SyntaxEnvironment {
    key: SyntaxEnvironmentKey,
    operators: Arc<OperatorTable>,
    provenance: Arc<[SyntaxDependencyProvenance]>,
}

impl SyntaxEnvironment {
    /// Construct an environment with no imported dynamic operators.
    pub fn empty() -> Self {
        Self {
            key: SyntaxEnvironmentKey::EMPTY,
            operators: Arc::new(OperatorTable::empty()),
            provenance: Arc::from([]),
        }
    }

    /// Validates and stores the imported-only syntax facts selected for one consumer file.
    pub fn from_imported(
        key: SyntaxEnvironmentKey,
        operators: Arc<OperatorTable>,
        provenance: Arc<[SyntaxDependencyProvenance]>,
    ) -> Result<Self, SyntaxEnvironmentBuildError> {
        for (entry, sites) in operators.entries_with_sites() {
            for fixity in [
                OperatorFixity::Prefix,
                OperatorFixity::Infix,
                OperatorFixity::Suffix,
                OperatorFixity::Nullfix,
            ] {
                let Some(site) = sites.site(fixity) else {
                    continue;
                };
                match site.origin() {
                    OperatorOrigin::Local => {
                        return Err(
                            SyntaxEnvironmentBuildError::ImportedTableContainsLocalOrigin {
                                spelling: entry.spelling().into(),
                                fixity,
                                range: site.range().clone(),
                            },
                        );
                    }
                    OperatorOrigin::Imported(dependency)
                        if provenance.get(dependency.index()).is_none() =>
                    {
                        return Err(SyntaxEnvironmentBuildError::MissingDependencyProvenance {
                            spelling: entry.spelling().into(),
                            fixity,
                            dependency,
                            range: site.range().clone(),
                        });
                    }
                    OperatorOrigin::Imported(_) => {}
                }
            }
        }

        Ok(Self {
            key,
            operators,
            provenance,
        })
    }

    /// Compile operator capabilities from already scanned imported headers.
    /// Each header sees its own declarations and the public operators of the
    /// preceding dependencies, as when loading the prelude and std::testing.
    /// Each header is paired with the environment-local dependency slot that
    /// identifies its provenance record. This is the source-authenticated
    /// construction path for callers that resolve imported syntax themselves.
    pub fn from_imported_headers<'a>(
        key: SyntaxEnvironmentKey,
        dependencies: impl IntoIterator<Item = (SyntaxDependencySlot, &'a HeaderInfo)>,
        provenance: Arc<[SyntaxDependencyProvenance]>,
    ) -> Result<Self, SyntaxEnvironmentBuildError> {
        let mut builder = OperatorTableBuilder::default();
        for (dependency, header) in dependencies {
            if provenance.get(dependency.index()).is_none() {
                return Err(SyntaxEnvironmentBuildError::DependencyWithoutProvenance {
                    dependency,
                });
            }
            let resolved = resolve(header, |name| builder.infix(name));
            if let Some(&(index, _)) = resolved.failures.first() {
                return Err(SyntaxEnvironmentBuildError::InvalidImportedOperator {
                    range: header.operators()[index].range().clone(),
                });
            }
            for operator in resolved.declarations.iter() {
                if operator.visibility() != Visibility::Public {
                    continue;
                }
                builder
                    .merge(imported_from_header_operator(operator.clone(), dependency))
                    .map_err(map_imported_table_error)?;
            }
        }
        Self::from_imported(key, Arc::new(builder.build()), provenance)
    }

    /// Extend this file's syntax with selected infixes from one dependency.
    /// The caller resolves visibility (including same-band `our`), supplies
    /// each imported spelling after aliasing, and keys the combined inputs.
    /// Aliases retain the original declaration's range and binding powers.
    /// Supply resolved declarations from the defining file for 'like'.
    pub fn with_imported_infixes<'a>(
        &self,
        key: SyntaxEnvironmentKey,
        provenance: SyntaxDependencyProvenance,
        operators: impl IntoIterator<Item = (&'a HeaderOperator, &'a str)>,
    ) -> Result<Self, SyntaxEnvironmentBuildError> {
        let mut builder = OperatorTableBuilder::default();
        seed_imported(&mut builder, &self.operators).map_err(map_imported_table_error)?;
        let slot = SyntaxDependencySlot::from_index(self.provenance.len());
        for (operator, spelling) in operators {
            let invalid = || SyntaxEnvironmentBuildError::InvalidImportedOperator {
                range: operator.range().clone(),
            };
            if operator.fixity() != OperatorFixity::Infix
                || operator.visibility() == Visibility::Private
                || operator.binding_power().like().is_some()
            {
                return Err(invalid());
            }
            let mut selected = operator.clone();
            spelling.clone_into(&mut selected.name);
            builder
                .merge(imported_from_header_operator(
                    selected,
                    slot.ok_or_else(invalid)?,
                ))
                .map_err(map_imported_table_error)?;
        }
        let mut sources = self.provenance.to_vec();
        sources.push(provenance);
        Self::from_imported(key, Arc::new(builder.build()), sources.into())
    }

    pub fn key(&self) -> SyntaxEnvironmentKey {
        self.key
    }

    pub fn operators(&self) -> &OperatorTable {
        &self.operators
    }

    pub(crate) fn shared_operators(&self) -> Arc<OperatorTable> {
        Arc::clone(&self.operators)
    }

    pub fn provenance(&self) -> &[SyntaxDependencyProvenance] {
        &self.provenance
    }

    pub fn dependency(&self, slot: SyntaxDependencySlot) -> Option<&SyntaxDependencyProvenance> {
        self.provenance.get(slot.index())
    }
}

fn map_imported_table_error(error: OperatorTableBuildError) -> SyntaxEnvironmentBuildError {
    match error {
        OperatorTableBuildError::EmptySpelling { range } => {
            SyntaxEnvironmentBuildError::InvalidImportedOperator { range }
        }
        OperatorTableBuildError::ConflictingFixity {
            spelling,
            fixity,
            first_origin,
            first_range,
            second_origin,
            second_range,
        } => SyntaxEnvironmentBuildError::ConflictingImportedFixity {
            spelling,
            fixity,
            first_origin,
            first_range,
            second_origin,
            second_range,
        },
    }
}

impl Default for SyntaxEnvironment {
    fn default() -> Self {
        Self::empty()
    }
}

/// Opaque identity of the syntax inputs selected for a parse.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SyntaxEnvironmentKey(u64);

impl SyntaxEnvironmentKey {
    pub const EMPTY: Self = Self(0);

    /// Construct an opaque key from a caller-owned stable environment
    /// fingerprint. Equal keys assert equal imported syntax inputs.
    pub const fn from_fingerprint(value: u64) -> Self {
        Self(value)
    }
}

/// Environment-local ordinal identifying a syntax dependency provenance record.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SyntaxDependencySlot(u32);

impl SyntaxDependencySlot {
    pub fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index).ok().map(Self)
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Provenance for one syntax dependency selected by syntax planning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SyntaxDependencyProvenance {
    module_label: Arc<str>,
    revision: SourceRevision,
}

impl SyntaxDependencyProvenance {
    pub fn new(module_label: Arc<str>, revision: SourceRevision) -> Self {
        Self {
            module_label,
            revision,
        }
    }

    pub fn module_label(&self) -> &str {
        &self.module_label
    }

    pub fn revision(&self) -> SourceRevision {
        self.revision
    }
}

/// Rejection from the imported syntax-environment construction boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SyntaxEnvironmentBuildError {
    ImportedTableContainsLocalOrigin {
        spelling: Box<str>,
        fixity: OperatorFixity,
        range: Range<usize>,
    },
    MissingDependencyProvenance {
        spelling: Box<str>,
        fixity: OperatorFixity,
        dependency: SyntaxDependencySlot,
        range: Range<usize>,
    },
    DependencyWithoutProvenance {
        dependency: SyntaxDependencySlot,
    },
    InvalidImportedOperator {
        range: Range<usize>,
    },
    ConflictingImportedFixity {
        spelling: Box<str>,
        fixity: OperatorFixity,
        first_origin: OperatorOrigin,
        first_range: Range<usize>,
        second_origin: OperatorOrigin,
        second_range: Range<usize>,
    },
}

/// Identity of the source snapshot represented by a phase product.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SourceRevision(u64);

impl SourceRevision {
    /// Placeholder used until revision allocation is owned by compiler queries.
    pub const UNTRACKED: Self = Self(0);

    /// Construct a revision label from a caller-owned stable content
    /// fingerprint. This identifies source bytes; it does not certify them.
    pub const fn from_fingerprint(value: u64) -> Self {
        Self(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::{
        BindingPower as HeaderBindingPower, BindingPowers, HeaderOperator, Visibility,
        operator_compilation::compile_full_parse_operators,
        operator_table::{BindingPower, OperatorDeclaration, OperatorFixities},
    };

    #[test]
    fn like_exports_concrete_powers_without_exporting_the_private_reference() {
        let base = crate::scan_header("pub infix (one) 6 6.1 = f".into());
        let source: Arc<str> =
            "pub infix (three) like (two) = h\nmy infix (two) like (one) = g".into();
        let header = Arc::new(crate::scan_header(source.clone()));
        let first = SyntaxDependencyProvenance::new("base".into(), SourceRevision::UNTRACKED);
        let second = SyntaxDependencyProvenance::new("ops".into(), SourceRevision::UNTRACKED);
        let env = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(1),
            [
                (SyntaxDependencySlot(0), &base),
                (SyntaxDependencySlot(1), &header),
            ],
            Arc::from([first.clone(), second.clone()]),
        )
        .unwrap();
        let def = env.operators().definition("three").unwrap();
        assert_eq!(def.infix_binding_powers().unwrap(), (&[6][..], &[6, 1][..]));
        assert!(env.operators().definition("two").is_none());
        let select = |op| {
            SyntaxEnvironment::empty().with_imported_infixes(
                SyntaxEnvironmentKey(2),
                second.clone(),
                [(op, "alias")],
            )
        };
        assert!(matches!(
            select(&header.operators()[0]),
            Err(SyntaxEnvironmentBuildError::InvalidImportedOperator { .. })
        ));
        let prelude = SyntaxEnvironment::empty()
            .with_imported_infixes(
                SyntaxEnvironmentKey(3),
                first,
                [(&base.operators()[0], "one")],
            )
            .unwrap();
        let parsed = crate::parse_file(source, header.clone(), Arc::new(prelude));
        assert!(parsed.syntax_diagnostics().unwrap().is_empty());
        let selected = select(&parsed.resolved_operators()[0]).unwrap();
        assert_eq!(
            selected
                .operators()
                .definition("alias")
                .unwrap()
                .infix_binding_powers(),
            def.infix_binding_powers()
        );
    }

    #[test]
    fn selected_infixes_keep_original_sites_and_existing_fixities() {
        let base = crate::scan_header("pub prefix (combine) 8 = f".into());
        let source = crate::scan_header(
            "our infix (join) 5 5.1 = f\npub infix (then) 4 4.1 = g\npub infix (skip) 2 3 = h"
                .into(),
        );
        let first = SyntaxDependencyProvenance::new("base".into(), SourceRevision::UNTRACKED);
        let second =
            SyntaxDependencyProvenance::new("ops".into(), SourceRevision::from_fingerprint(7));
        let env = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(1),
            [(SyntaxDependencySlot(0), &base)],
            Arc::from([first.clone()]),
        )
        .unwrap();
        let ops = source.operators();
        let extended = env
            .with_imported_infixes(
                SyntaxEnvironmentKey(2),
                second.clone(),
                [(&ops[0], "combine"), (&ops[1], "then")],
            )
            .unwrap();
        assert_eq!(extended.key(), SyntaxEnvironmentKey(2));
        assert_eq!(extended.provenance(), &[first, second]);
        let old = env.operators().definition("combine").unwrap();
        let new = extended.operators().definition("combine").unwrap();
        assert!(old.infix_binding_powers().is_none());
        assert_eq!(
            new.prefix_right_binding_power(),
            old.prefix_right_binding_power()
        );
        assert_eq!(
            new.declaration_site(OperatorFixity::Prefix),
            old.declaration_site(OperatorFixity::Prefix)
        );
        assert_eq!(new.infix_binding_powers().unwrap(), (&[5][..], &[5, 1][..]));
        for (name, op) in [("combine", &ops[0]), ("then", &ops[1])] {
            let site = extended
                .operators()
                .definition(name)
                .unwrap()
                .declaration_site(OperatorFixity::Infix)
                .unwrap();
            assert_eq!(
                site.origin(),
                OperatorOrigin::Imported(SyntaxDependencySlot(1))
            );
            assert_eq!(site.range(), op.range());
        }
        assert!(extended.operators().definition("join").is_none());
        assert!(extended.operators().definition("skip").is_none());
    }

    #[test]
    fn selected_infixes_reject_invalid_selections_and_report_both_conflicting_sites() {
        let header = crate::scan_header(
            "my infix (hidden) 1 2 = f\npub prefix (neg) 7 = g\npub infix (add) 3 4 = h".into(),
        );
        let ops = header.operators();
        let source = SyntaxDependencyProvenance::new("ops".into(), SourceRevision::UNTRACKED);
        let key = SyntaxEnvironmentKey(1);
        for (op, name) in [(&ops[0], "hidden"), (&ops[1], "neg"), (&ops[2], "")] {
            let error = SyntaxEnvironment::empty()
                .with_imported_infixes(key, source.clone(), [(op, name)])
                .unwrap_err();
            assert_eq!(
                error,
                SyntaxEnvironmentBuildError::InvalidImportedOperator {
                    range: op.range().clone(),
                }
            );
        }
        let env = SyntaxEnvironment::empty()
            .with_imported_infixes(key, source, [(&ops[2], "plus")])
            .unwrap();
        let other = crate::scan_header("our infix (plus) 3 4 = g".into());
        let next = &other.operators()[0];
        let error = env
            .with_imported_infixes(
                SyntaxEnvironmentKey(2),
                SyntaxDependencyProvenance::new("other".into(), SourceRevision::UNTRACKED),
                [(next, "plus")],
            )
            .unwrap_err();
        assert_eq!(
            error,
            SyntaxEnvironmentBuildError::ConflictingImportedFixity {
                spelling: "plus".into(),
                fixity: OperatorFixity::Infix,
                first_origin: OperatorOrigin::Imported(SyntaxDependencySlot(0)),
                first_range: ops[2].range().clone(),
                second_origin: OperatorOrigin::Imported(SyntaxDependencySlot(1)),
                second_range: next.range().clone(),
            }
        );
    }

    #[test]
    fn imported_header_operator_selects_parser_capability_with_source_provenance() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let source: Arc<crate::SourceText> =
            Arc::from("pub infix (+) 5.0.0 5.0.1 = \\x -> \\y -> x.add y");
        let header = crate::scan_header(Arc::clone(&source));
        assert_eq!(header.operators().len(), 1);
        assert_eq!(header.operators()[0].name(), "+");
        let provenance = Arc::from([SyntaxDependencyProvenance::new(
            Arc::from("std/core/ops.yu"),
            SourceRevision::UNTRACKED,
        )]);
        let environment = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(11),
            [(dependency, &header)],
            Arc::clone(&provenance),
        )
        .expect("the scanned imported header supplies the operator");

        let sites = environment
            .operators()
            .fixity_sites("+")
            .expect("imported plus entry");
        let site = sites.site(OperatorFixity::Infix).expect("infix capability");
        assert_eq!(site.origin(), OperatorOrigin::Imported(dependency));
        assert_eq!(site.range(), header.operators()[0].range());
        assert!(Arc::ptr_eq(&provenance, &environment.provenance));

        let consumer: Arc<crate::SourceText> = Arc::from(
            "// println is a library effect handled by the host.\n\nprintln \"hello from Yulang\"\nsay: 1 + 2\n",
        );
        assert_eq!(consumer.len(), 92);
        let parsed = crate::parse_file(
            Arc::clone(&consumer),
            Arc::new(crate::scan_header(Arc::clone(&consumer))),
            Arc::new(environment),
        );
        assert!(
            parsed
                .syntax_diagnostics()
                .expect("diagnostics are available")
                .is_empty()
        );
        assert!(parsed.operators().definition("+").is_some());
        let selected = parsed
            .operator_provenance("+", OperatorFixity::Infix)
            .expect("the accepted use selects an exact imported declaration");
        assert_eq!(
            selected.declaration().origin(),
            OperatorOrigin::Imported(dependency)
        );
        assert_eq!(
            selected.declaration().range(),
            header.operators()[0].range()
        );
        assert_eq!(
            selected.dependency().unwrap().module_label(),
            "std/core/ops.yu"
        );
        assert_eq!(
            selected.dependency().unwrap().revision(),
            SourceRevision::UNTRACKED
        );
        assert!(
            parsed
                .operator_provenance("+", OperatorFixity::Prefix)
                .is_none()
        );
    }

    #[test]
    fn local_operator_use_provenance_does_not_acquire_imported_identity() {
        let source: Arc<crate::SourceText> = Arc::from("infix (+) 5.0.0 5.0.1 = f\n1 + 2");
        let parsed = crate::parse_file(
            Arc::clone(&source),
            Arc::new(crate::scan_header(source)),
            Arc::new(SyntaxEnvironment::empty()),
        );
        let selected = parsed
            .operator_provenance("+", OperatorFixity::Infix)
            .expect("local infix declaration is retained");
        assert_eq!(selected.declaration().origin(), OperatorOrigin::Local);
        assert!(selected.dependency().is_none());
    }

    #[test]
    fn imported_header_operators_require_provenance_even_without_operator_sites() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let source: Arc<crate::SourceText> = Arc::from("pub id x = x");
        let header = crate::scan_header(source);

        let error = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(12),
            [(dependency, &header)],
            Arc::from([]),
        )
        .expect_err("an imported header cannot be detached from its dependency identity");

        assert_eq!(
            error,
            SyntaxEnvironmentBuildError::DependencyWithoutProvenance { dependency }
        );
    }

    #[test]
    fn imported_header_operators_exclude_nonpublic_declarations() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let source: Arc<crate::SourceText> =
            Arc::from("infix (+) 5.0.0 5.0.1 = \\x -> \\y -> x.add y");
        let header = crate::scan_header(source);
        assert_eq!(header.operators().len(), 1);
        assert_ne!(header.operators()[0].visibility(), Visibility::Public);
        let provenance = Arc::from([SyntaxDependencyProvenance::new(
            Arc::from("dependency/private-operator.yu"),
            SourceRevision::UNTRACKED,
        )]);

        let environment = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(14),
            [(dependency, &header)],
            provenance,
        )
        .expect("private source declarations do not corrupt the import");

        assert!(environment.operators().definition("+").is_none());
    }

    #[test]
    fn imported_header_operator_conflicts_preserve_both_source_sites() {
        let first_dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let second_dependency = SyntaxDependencySlot::from_index(1).expect("second slot fits");
        let first_source: Arc<crate::SourceText> =
            Arc::from("pub infix (+) 5.0.0 5.0.1 = \\x -> \\y -> x.add y");
        let second_source: Arc<crate::SourceText> =
            Arc::from("pub infix (+) 6.0.0 6.0.1 = \\x -> \\y -> x.add y");
        let first = crate::scan_header(first_source);
        let second = crate::scan_header(second_source);
        let provenance = Arc::from([
            SyntaxDependencyProvenance::new(
                Arc::from("std/core/ops.yu"),
                SourceRevision::UNTRACKED,
            ),
            SyntaxDependencyProvenance::new(Arc::from("other/ops.yu"), SourceRevision::UNTRACKED),
        ]);

        let error = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey(13),
            [(first_dependency, &first), (second_dependency, &second)],
            provenance,
        )
        .expect_err("same-fixity imported declarations cannot silently replace one another");

        assert!(matches!(error,
            SyntaxEnvironmentBuildError::ConflictingImportedFixity {
                spelling,
                fixity: OperatorFixity::Infix,
                first_origin: OperatorOrigin::Imported(found_first),
                second_origin: OperatorOrigin::Imported(found_second),
                ..
            } if spelling.as_ref() == "+" && found_first == first_dependency && found_second == second_dependency
        ));
    }

    #[test]
    fn imported_environment_rejects_a_full_table_with_local_sites() {
        let operators = Arc::new(
            OperatorTable::from_declarations([OperatorDeclaration::at_range(
                "+",
                OperatorFixities::new()
                    .with_prefix(crate::operator_table::BindingPower::scalar(70)),
                4..12,
            )])
            .expect("local full table should build"),
        );

        let error =
            SyntaxEnvironment::from_imported(SyntaxEnvironmentKey(1), operators, Arc::from([]))
                .expect_err("a different file's full table must not become imported input");

        assert_eq!(
            error,
            SyntaxEnvironmentBuildError::ImportedTableContainsLocalOrigin {
                spelling: "+".into(),
                fixity: OperatorFixity::Prefix,
                range: 4..12,
            }
        );
    }

    #[test]
    fn imported_environment_rejects_an_out_of_range_dependency_slot() {
        let missing_dependency = SyntaxDependencySlot::from_index(1).expect("slot fits");
        let operators = Arc::new(
            OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
                "+",
                OperatorFixities::new()
                    .with_prefix(crate::operator_table::BindingPower::scalar(70)),
                missing_dependency,
                4..12,
            )])
            .expect("imported table should build"),
        );
        let provenance = Arc::from([SyntaxDependencyProvenance::new(
            Arc::from("dependency"),
            SourceRevision::UNTRACKED,
        )]);

        let error =
            SyntaxEnvironment::from_imported(SyntaxEnvironmentKey(1), operators, provenance)
                .expect_err("missing dependency provenance must be rejected");

        assert_eq!(
            error,
            SyntaxEnvironmentBuildError::MissingDependencyProvenance {
                spelling: "+".into(),
                fixity: OperatorFixity::Prefix,
                dependency: missing_dependency,
                range: 4..12,
            }
        );
    }

    #[test]
    fn imported_environment_keeps_received_arcs_and_unused_provenance() {
        let operators = Arc::new(OperatorTable::empty());
        let provenance = Arc::from([SyntaxDependencyProvenance::new(
            Arc::from("dependency without operators"),
            SourceRevision::UNTRACKED,
        )]);

        let environment = SyntaxEnvironment::from_imported(
            SyntaxEnvironmentKey(1),
            Arc::clone(&operators),
            Arc::clone(&provenance),
        )
        .expect("unused dependency provenance is valid");

        assert!(Arc::ptr_eq(&operators, &environment.operators));
        assert!(Arc::ptr_eq(&provenance, &environment.provenance));
        assert_eq!(
            environment
                .dependency(SyntaxDependencySlot::from_index(0).expect("first slot fits"))
                .expect("stored dependency")
                .module_label(),
            "dependency without operators"
        );
    }

    #[test]
    fn full_parse_merge_does_not_mutate_environment_operator_sites() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let operators = Arc::new(
            OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
                "+",
                OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
                dependency,
                4..12,
            )])
            .expect("imported table should build"),
        );
        let provenance = Arc::from([SyntaxDependencyProvenance::new(
            Arc::from("dependency"),
            SourceRevision::UNTRACKED,
        )]);
        let environment = SyntaxEnvironment::from_imported(
            SyntaxEnvironmentKey(1),
            Arc::clone(&operators),
            provenance,
        )
        .expect("validated imported environment");
        let (_, before_sites) = environment
            .operators()
            .entries_with_sites()
            .next()
            .expect("imported entry");
        let before_prefix = before_sites
            .site(OperatorFixity::Prefix)
            .cloned()
            .expect("imported prefix site");
        let local = [HeaderOperator::new(
            20..36,
            "+".to_owned(),
            OperatorFixity::Infix,
            Visibility::Private,
            false,
            BindingPowers::infix(
                HeaderBindingPower::from_components([40]),
                HeaderBindingPower::from_components([41]),
            ),
        )];

        let merged = compile_full_parse_operators(environment.operators(), &local)
            .expect("merge builds a separate full parse table");

        assert!(Arc::ptr_eq(&operators, &environment.operators));
        let (_, after_sites) = environment
            .operators()
            .entries_with_sites()
            .next()
            .expect("imported entry remains unchanged");
        assert_eq!(
            after_sites.site(OperatorFixity::Prefix),
            Some(&before_prefix)
        );
        assert!(after_sites.site(OperatorFixity::Infix).is_none());
        assert!(
            merged
                .get("+")
                .expect("merged entry")
                .fixities()
                .infix()
                .is_some()
        );
    }
}
