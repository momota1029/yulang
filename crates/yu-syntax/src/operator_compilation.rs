//! Compile imported and source-header operator declarations into a full-parse table.

use std::{collections::HashMap, ops::Range, sync::Arc};

use crate::{
    BindingPower as HeaderBindingPower, BindingPowers, HeaderInfo, HeaderOperator,
    operator_table::{
        BindingPower, InfixFixity, OperatorDeclaration, OperatorFixities, OperatorFixity,
        OperatorOrigin, OperatorTable, OperatorTableBuildError, OperatorTableBuilder,
    },
};

/// Keep the scanned facts intact for source ranges and for reparsing in a
/// different environment. Only concrete declarations reach the table or linker.
#[derive(Clone, Debug)]
pub(crate) struct ResolvedOperators {
    pub(crate) declarations: Arc<[HeaderOperator]>,
    pub(crate) failures: Vec<(usize, ReferenceFailure)>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ReferenceFailure {
    Missing,
    Cycle,
}

/// Each reference has at most one successor. Walk a path iteratively, then
/// propagate the result back once, including failed paths. Report only the
/// edge that closes a cycle or names a missing infix.
pub(crate) fn resolve<'a>(
    header: &HeaderInfo,
    imported: impl Fn(&str) -> Option<&'a InfixFixity>,
) -> ResolvedOperators {
    let raw = header.operators();
    if !raw.iter().any(|op| op.binding_power().like().is_some()) {
        return ResolvedOperators {
            declarations: header.operators.clone(),
            failures: Vec::new(),
        };
    }
    let mut first = HashMap::new();
    for (index, op) in raw.iter().enumerate() {
        if op.fixity() == OperatorFixity::Infix {
            first.entry(op.name()).or_insert(index);
        }
    }
    #[derive(Clone, Copy)]
    enum State {
        Fresh,
        Visiting,
        Done,
    }
    let mut state = vec![State::Fresh; raw.len()];
    let mut declarations = raw.to_vec();
    let mut failures = Vec::new();
    let mut path = Vec::new();
    for start in 0..raw.len() {
        if raw[start].binding_power().like().is_none() || !matches!(state[start], State::Fresh) {
            continue;
        }
        let mut index = start;
        let powers = loop {
            let Some((name, _)) = raw[index].binding_power().like() else {
                break Some(raw[index].binding_power().clone());
            };
            state[index] = State::Visiting;
            path.push(index);
            if let Some(infix) = imported(name) {
                break Some(BindingPowers::infix(
                    HeaderBindingPower::from_components(infix.left_binding_power().components()),
                    HeaderBindingPower::from_components(infix.right_binding_power().components()),
                ));
            }
            let Some(&next) = first.get(name) else {
                failures.push((index, ReferenceFailure::Missing));
                break None;
            };
            match state[next] {
                State::Fresh => index = next,
                State::Visiting => {
                    failures.push((index, ReferenceFailure::Cycle));
                    break None;
                }
                State::Done => {
                    let powers = declarations[next].binding_power();
                    break powers.like().is_none().then(|| powers.clone());
                }
            }
        };
        for i in path.drain(..) {
            state[i] = State::Done;
            if let Some(powers) = &powers {
                declarations[i].binding_power = powers.clone();
            }
        }
    }
    declarations.retain(|op| op.binding_power().like().is_none());
    ResolvedOperators {
        declarations: declarations.into(),
        failures,
    }
}

/// Compiles the immutable full-parse table without modifying the imported table.
#[cfg(test)]
pub(crate) fn compile_full_parse_operators(
    imported: &OperatorTable,
    local: &[HeaderOperator],
) -> Result<OperatorTable, OperatorTableBuildError> {
    let mut builder = OperatorTableBuilder::default();
    seed_imported(&mut builder, imported)?;
    builder.extend(local.iter().cloned().map(from_header_operator))?;
    Ok(builder.build())
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RejectedOperatorFixity {
    pub(crate) spelling: Box<str>,
    pub(crate) fixity: OperatorFixity,
    pub(crate) first_origin: OperatorOrigin,
    pub(crate) first_range: Range<usize>,
    pub(crate) second_origin: OperatorOrigin,
    pub(crate) second_range: Range<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FullParseOperatorConstructionError {
    EmptySpelling {
        origin: OperatorOrigin,
        range: Range<usize>,
    },
}

/// Builds the one immutable effective full-parse table, without diagnostics.
///
/// Imported capabilities merge first, then source-header declarations in source
/// order. The first accepted capability wins a duplicate spelling/fixity; the
/// later declaration is ignored here and is reported separately by
/// [`conflicting_local_operators`] against this exact table.
pub(crate) fn effective_full_parse_operators(
    imported: &OperatorTable,
    local: &[HeaderOperator],
) -> Result<OperatorTable, FullParseOperatorConstructionError> {
    let mut builder = OperatorTableBuilder::default();
    for (entry, sites) in imported.entries_with_sites() {
        for fixity in [
            OperatorFixity::Prefix,
            OperatorFixity::Infix,
            OperatorFixity::Suffix,
            OperatorFixity::Nullfix,
        ] {
            let Some(site) = sites.site(fixity) else {
                continue;
            };
            merge_effective(
                &mut builder,
                OperatorDeclaration::from_site(
                    entry.spelling(),
                    fixities_for(entry.fixities(), fixity),
                    site,
                ),
            )?;
        }
    }
    for header in local.iter().cloned() {
        merge_effective(&mut builder, from_header_operator(header))?;
    }
    Ok(builder.build())
}

fn merge_effective(
    builder: &mut OperatorTableBuilder,
    declaration: OperatorDeclaration,
) -> Result<(), FullParseOperatorConstructionError> {
    let origin = declaration.origin();
    match builder.merge(declaration) {
        Ok(()) => Ok(()),
        Err(OperatorTableBuildError::ConflictingFixity { .. }) => Ok(()),
        Err(OperatorTableBuildError::EmptySpelling { range }) => {
            Err(FullParseOperatorConstructionError::EmptySpelling { origin, range })
        }
    }
}

/// Every local header declaration that the retained effective table did not
/// accept, paired with the site that already won its spelling and fixity.
///
/// This is analysis over the one table the parser used. It recompiles nothing,
/// mutates no CST, and retains no parser-produced conflict vector.
pub(crate) fn conflicting_local_operators(
    table: &OperatorTable,
    local: &[HeaderOperator],
) -> Vec<RejectedOperatorFixity> {
    let mut conflicts = Vec::new();
    for header in local {
        let Some(site) = table
            .fixity_sites(header.name())
            .and_then(|sites| sites.site(header.fixity()))
        else {
            continue;
        };
        if site.origin() == OperatorOrigin::Local && site.range() == header.range() {
            continue;
        }
        conflicts.push(RejectedOperatorFixity {
            spelling: header.name().into(),
            fixity: header.fixity(),
            first_origin: site.origin(),
            first_range: site.range().clone(),
            second_origin: OperatorOrigin::Local,
            second_range: header.range().clone(),
        });
    }
    conflicts
}

/// Compiles declaration-local header facts into spelling-level fixities.
#[cfg(test)]
pub(crate) fn from_header_operators(
    operators: impl IntoIterator<Item = HeaderOperator>,
) -> Result<OperatorTable, OperatorTableBuildError> {
    OperatorTable::from_declarations(operators.into_iter().map(from_header_operator))
}

fn from_header_operator(header: HeaderOperator) -> OperatorDeclaration {
    declaration_from_header(header, None)
}

pub(crate) fn imported_from_header_operator(
    header: HeaderOperator,
    dependency: crate::SyntaxDependencySlot,
) -> OperatorDeclaration {
    declaration_from_header(header, Some(dependency))
}

fn declaration_from_header(
    header: HeaderOperator,
    imported_from: Option<crate::SyntaxDependencySlot>,
) -> OperatorDeclaration {
    let fixities = match header.fixity() {
        OperatorFixity::Prefix => OperatorFixities::new().with_prefix(binding_power_from_header(
            header
                .binding_power()
                .right()
                .expect("prefix header facts require a right binding power"),
        )),
        OperatorFixity::Infix => OperatorFixities::new().with_infix(
            binding_power_from_header(
                header
                    .binding_power()
                    .left()
                    .expect("infix header facts require a left binding power"),
            ),
            binding_power_from_header(
                header
                    .binding_power()
                    .right()
                    .expect("infix header facts require a right binding power"),
            ),
        ),
        OperatorFixity::Suffix => OperatorFixities::new().with_suffix(binding_power_from_header(
            header
                .binding_power()
                .left()
                .expect("suffix header facts require a left binding power"),
        )),
        OperatorFixity::Nullfix => OperatorFixities::new().with_nullfix(),
    };
    match imported_from {
        Some(dependency) => OperatorDeclaration::imported_at_range(
            header.name(),
            fixities,
            dependency,
            header.range().clone(),
        ),
        None => OperatorDeclaration::at_range(header.name(), fixities, header.range().clone()),
    }
}

fn binding_power_from_header(power: &HeaderBindingPower) -> BindingPower {
    let (first, rest) = power
        .components()
        .split_first()
        .expect("header binding powers are never empty");
    BindingPower::new(*first, rest.iter().copied())
}

pub(crate) fn seed_imported(
    builder: &mut OperatorTableBuilder,
    imported: &OperatorTable,
) -> Result<(), OperatorTableBuildError> {
    for (entry, sites) in imported.entries_with_sites() {
        for fixity in [
            OperatorFixity::Prefix,
            OperatorFixity::Infix,
            OperatorFixity::Suffix,
            OperatorFixity::Nullfix,
        ] {
            let Some(site) = sites.site(fixity) else {
                continue;
            };
            let fixities = fixities_for(entry.fixities(), fixity);
            builder.merge(OperatorDeclaration::from_site(
                entry.spelling(),
                fixities,
                site,
            ))?;
        }
    }
    Ok(())
}

fn fixities_for(fixities: &OperatorFixities, fixity: OperatorFixity) -> OperatorFixities {
    match fixity {
        OperatorFixity::Prefix => OperatorFixities::new().with_prefix(
            fixities
                .prefix()
                .expect("operator site and fixity presence must agree")
                .right_binding_power()
                .clone(),
        ),
        OperatorFixity::Infix => {
            let infix = fixities
                .infix()
                .expect("operator site and fixity presence must agree");
            OperatorFixities::new().with_infix(
                infix.left_binding_power().clone(),
                infix.right_binding_power().clone(),
            )
        }
        OperatorFixity::Suffix => OperatorFixities::new().with_suffix(
            fixities
                .suffix()
                .expect("operator site and fixity presence must agree")
                .left_binding_power()
                .clone(),
        ),
        OperatorFixity::Nullfix => OperatorFixities::new().with_nullfix(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BindingPowers, SyntaxDependencySlot, Visibility, operator_table::OperatorKindSet};

    #[test]
    fn compiles_separate_header_declarations_into_one_full_fixity_entry() {
        let headers = [
            HeaderOperator::new(
                0..20,
                "..".to_owned(),
                OperatorFixity::Nullfix,
                Visibility::Public,
                false,
                BindingPowers::nullfix(),
            ),
            HeaderOperator::new(
                21..48,
                "..".to_owned(),
                OperatorFixity::Prefix,
                Visibility::Public,
                false,
                BindingPowers::prefix(HeaderBindingPower::from_components([8, 0, 0])),
            ),
            HeaderOperator::new(
                49..76,
                "..".to_owned(),
                OperatorFixity::Suffix,
                Visibility::Public,
                false,
                BindingPowers::suffix(HeaderBindingPower::from_components([8, 0, 0])),
            ),
            HeaderOperator::new(
                77..112,
                "..".to_owned(),
                OperatorFixity::Infix,
                Visibility::Public,
                false,
                BindingPowers::infix(
                    HeaderBindingPower::from_components([4, 0, 0]),
                    HeaderBindingPower::from_components([4, 0, 1]),
                ),
            ),
        ];

        let table = from_header_operators(headers)
            .expect("distinct fixities for one spelling should aggregate");
        let entry = table.get("..").expect("aggregated spelling should exist");
        assert!(entry.fixities().kinds().contains(
            OperatorKindSet::PREFIX
                | OperatorKindSet::INFIX
                | OperatorKindSet::SUFFIX
                | OperatorKindSet::NULLFIX
        ));
        assert_eq!(
            entry
                .fixities()
                .infix()
                .expect("infix capability")
                .right_binding_power()
                .components(),
            &[4, 0, 1]
        );
    }

    #[test]
    fn full_parse_merge_preserves_imported_sites_and_adds_local_fixities() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let imported = OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
            "<+>",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
            dependency,
            8..21,
        )])
        .expect("imported prefix should build");
        let local = [HeaderOperator::new(
            30..48,
            "<+>".to_owned(),
            OperatorFixity::Infix,
            Visibility::Private,
            false,
            BindingPowers::infix(
                HeaderBindingPower::from_components([40]),
                HeaderBindingPower::from_components([41]),
            ),
        )];

        let merged = compile_full_parse_operators(&imported, &local)
            .expect("distinct imported and local fixities should aggregate");
        let entry = merged.get("<+>").expect("merged spelling should exist");
        assert_eq!(
            entry
                .fixities()
                .prefix()
                .expect("imported prefix")
                .right_binding_power(),
            &BindingPower::scalar(70)
        );
        assert_eq!(
            entry
                .fixities()
                .infix()
                .expect("local infix")
                .left_binding_power(),
            &BindingPower::scalar(40)
        );

        let (_, sites) = merged
            .entries_with_sites()
            .next()
            .expect("one merged entry");
        assert_eq!(
            sites
                .site(OperatorFixity::Prefix)
                .map(|site| (site.origin(), site.range().clone())),
            Some((OperatorOrigin::Imported(dependency), 8..21))
        );
        assert_eq!(
            sites
                .site(OperatorFixity::Infix)
                .map(|site| (site.origin(), site.range().clone())),
            Some((OperatorOrigin::Local, 30..48))
        );

        let (_, imported_sites) = imported
            .entries_with_sites()
            .next()
            .expect("imported entry remains available");
        assert_eq!(
            imported_sites
                .site(OperatorFixity::Prefix)
                .map(|site| (site.origin(), site.range().clone())),
            Some((OperatorOrigin::Imported(dependency), 8..21))
        );
        assert!(imported_sites.site(OperatorFixity::Infix).is_none());
    }

    #[test]
    fn full_parse_merge_reports_imported_fixity_before_local_conflict() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("first slot fits");
        let imported = OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
            "<+>",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
            dependency,
            8..21,
        )])
        .expect("imported prefix should build");
        let local = [HeaderOperator::new(
            30..47,
            "<+>".to_owned(),
            OperatorFixity::Prefix,
            Visibility::Private,
            false,
            BindingPowers::prefix(HeaderBindingPower::from_components([71])),
        )];

        let error = compile_full_parse_operators(&imported, &local)
            .expect_err("same fixity must retain imported declaration as first conflict");
        assert_eq!(
            error,
            OperatorTableBuildError::ConflictingFixity {
                spelling: "<+>".into(),
                fixity: OperatorFixity::Prefix,
                first_origin: OperatorOrigin::Imported(dependency),
                first_range: 8..21,
                second_origin: OperatorOrigin::Local,
                second_range: 30..47,
            }
        );
    }

    #[test]
    fn effective_full_parse_table_retains_first_local_fixity_and_later_capabilities() {
        let local = [
            HeaderOperator::new(
                0..15,
                "+".to_owned(),
                OperatorFixity::Prefix,
                Visibility::Private,
                false,
                BindingPowers::prefix(HeaderBindingPower::from_components([70])),
            ),
            HeaderOperator::new(
                16..31,
                "+".to_owned(),
                OperatorFixity::Prefix,
                Visibility::Private,
                false,
                BindingPowers::prefix(HeaderBindingPower::from_components([71])),
            ),
            HeaderOperator::new(
                32..49,
                "+".to_owned(),
                OperatorFixity::Infix,
                Visibility::Private,
                false,
                BindingPowers::infix(
                    HeaderBindingPower::from_components([40]),
                    HeaderBindingPower::from_components([41]),
                ),
            ),
        ];

        let table = effective_full_parse_operators(&OperatorTable::empty(), &local)
            .expect("duplicate fixity is recoverable");
        let entry = table.get("+").expect("accepted spelling");
        assert_eq!(
            entry
                .fixities()
                .prefix()
                .expect("first prefix remains accepted")
                .right_binding_power(),
            &BindingPower::scalar(70)
        );
        assert!(entry.fixities().infix().is_some());
        assert_eq!(
            conflicting_local_operators(&table, &local),
            [RejectedOperatorFixity {
                spelling: "+".into(),
                fixity: OperatorFixity::Prefix,
                first_origin: OperatorOrigin::Local,
                first_range: 0..15,
                second_origin: OperatorOrigin::Local,
                second_range: 16..31,
            }]
        );
    }

    #[test]
    fn effective_full_parse_table_retains_imported_first_fixity() {
        let dependency = SyntaxDependencySlot::from_index(0).expect("slot fits");
        let imported = OperatorTable::from_declarations([OperatorDeclaration::imported_at_range(
            "+",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
            dependency,
            4..18,
        )])
        .expect("imported table");
        let local = [HeaderOperator::new(
            20..35,
            "+".to_owned(),
            OperatorFixity::Prefix,
            Visibility::Private,
            false,
            BindingPowers::prefix(HeaderBindingPower::from_components([71])),
        )];

        let table = effective_full_parse_operators(&imported, &local)
            .expect("duplicate fixity is recoverable");
        let conflicts = conflicting_local_operators(&table, &local);
        assert_eq!(
            conflicts[0].first_origin,
            OperatorOrigin::Imported(dependency)
        );
        assert_eq!(conflicts[0].first_range, 4..18);
        assert_eq!(conflicts[0].second_range, 20..35);
        assert_eq!(
            table
                .fixity_sites("+")
                .and_then(|sites| sites.site(OperatorFixity::Prefix))
                .map(|site| (site.origin(), site.range().clone())),
            Some((OperatorOrigin::Imported(dependency), 4..18)),
            "analysis reads the same retained site the parser used"
        );
    }
}
