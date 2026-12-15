//! Compare the surface grammar of census files with the resolved Lean core.
//! See tools/census/lean_features.md for the interpretation of each column.
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Write},
    path::Path,
    sync::Arc,
};
use yu_syntax::{
    SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
    SyntaxEnvironmentKey, SyntaxKind as K, SyntaxNode as Node, parse_file, scan_header,
};

// Match the two imported operator tables of the standard Prelude without
// loading any Rust inference, VM, or declarations from the input.
fn standard() -> Arc<SyntaxEnvironment> {
    let mut hash = DefaultHasher::new();
    let headers = [
        include_str!("../../../lib/std/prelude.yu"),
        include_str!("../../../lib/std/testing.yu"),
    ]
    .map(|source| {
        source.hash(&mut hash);
        scan_header(source.into())
    });
    let sources = ["prelude", "std::testing"]
        .map(|name| SyntaxDependencyProvenance::new(name.into(), SourceRevision::UNTRACKED));
    Arc::new(
        SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
            headers
                .iter()
                .enumerate()
                .map(|(i, h)| (SyntaxDependencySlot::from_index(i).unwrap(), h)),
            sources.into(),
        )
        .expect("standard operator headers"),
    )
}
type Tags = BTreeSet<&'static str>;

#[derive(Default)]
struct Features {
    possible: Tags,
    gaps: Tags,
}

fn token(node: &Node, kind: K) -> Option<String> {
    node.children_with_tokens()
        .filter_map(|x| x.into_token())
        .find(|x| x.kind() == kind)
        .map(|x| x.text().to_string())
}

fn name(binding: &Node) -> Option<String> {
    let pattern = binding.first_child()?.first_child()?;
    let head = pattern
        .first_child()
        .filter(|n| n.kind() == K::IdentifierPattern)?;
    token(&head, K::Identifier)
}

// A parameter shadows a homonymous function. Never infer actual call
// targets from the names of fields, imports, handlers, or pattern arms.
fn parameter(node: &Node, id: &str) -> bool {
    node.ancestors().any(|n| match n.kind() {
        K::LambdaExpression => token(&n, K::Identifier).as_deref() == Some(id),
        K::CaseArm | K::CatchArm => n
            .children()
            .filter(|x| x.kind() == K::Pattern)
            .flat_map(|p| p.descendants())
            .any(|h| {
                h.kind() == K::IdentifierPattern && token(&h, K::Identifier).as_deref() == Some(id)
            }),
        K::BindingStatement => n
            .first_child()
            .and_then(|h| h.first_child())
            .is_some_and(|p| {
                p.children()
                    .skip(1)
                    .filter(|t| {
                        matches!(t.kind(), K::PatternCallTail | K::PatternMlApplicationTail)
                    })
                    .flat_map(|t| t.children())
                    .filter_map(|p| p.first_child())
                    .any(|h| {
                        h.kind() == K::IdentifierPattern
                            && token(&h, K::Identifier).as_deref() == Some(id)
                    })
            }),
        _ => false,
    })
}

impl Features {
    fn status(&self) -> &'static str {
        if self.gaps.contains("syntax") {
            "parse_error"
        } else if self.gaps.is_empty() {
            "candidate"
        } else {
            "gaps"
        }
    }

    fn identifier(
        &mut self,
        n: &Node,
        defs: &BTreeMap<String, rowan::TextSize>,
        acts: &BTreeSet<String>,
        edges: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        let Some(id) = token(n, K::Identifier) else {
            self.gaps.insert("name");
            return;
        };
        if matches!(id.as_str(), "true" | "false") {
            self.possible.insert("lit");
            self.gaps.insert("primitive");
            return;
        }
        if n.next_sibling().is_some_and(|p| p.kind() == K::PathTail) {
            if acts.contains(&id) {
                self.possible.insert("request");
            }
            if id == "std" {
                let parts: Vec<_> = n
                    .siblings(rowan::Direction::Next)
                    .skip(1)
                    .take_while(|p| p.kind() == K::PathTail)
                    .filter_map(|p| token(&p, K::Identifier))
                    .collect();
                if matches!(parts.as_slice(),[a,b,..] if a=="time" && b=="clock" || a=="io" && (b=="file"||b=="console"))
                {
                    self.gaps.insert("host");
                }
            }
            return;
        }
        if n.ancestors().any(|a| {
            a.kind() == K::BracedStatementBlockExpression
                && a.text().to_string().trim() == format!("{{{{{id}}}}}")
        }) {
            self.gaps.insert("fixture");
            return;
        }
        if parameter(n, &id) {
            self.possible.insert("var");
            return;
        }
        if let Some(start) = defs.get(&id) {
            self.possible.insert("var");
            if let Some(binding) = n.ancestors().find(|x| {
                x.kind() == K::BindingStatement && x.parent().is_some_and(|p| p.kind() == K::Root)
            }) && let Some(from) = name(&binding)
            {
                if *start > binding.text_range().start() {
                    self.gaps.insert("forward");
                }
                edges.entry(from).or_default().insert(id);
            }
            return;
        }
        if matches!(id.as_str(), "say" | "print" | "read_line") {
            self.gaps.insert("host");
        }
        if id == "do" {
            self.gaps.insert("do");
        }
        if id == "abort" {
            self.gaps.insert("abort");
        }
        self.gaps.insert("name");
    }

    fn inventory(root: &Node) -> Self {
        let mut out = Self::default();
        let top: Vec<_> = root.children().collect();
        if !top.last().is_some_and(|n| n.kind() == K::OperatorChain) {
            out.gaps.insert("no_tail");
        }
        if top
            .iter()
            .rev()
            .skip(1)
            .any(|n| n.kind() == K::OperatorChain)
        {
            out.gaps.insert("sequence");
        }
        let mut defs = BTreeMap::new();
        let mut edges = BTreeMap::<String, BTreeSet<String>>::new();
        for b in top.iter().filter(|n| n.kind() == K::BindingStatement) {
            if let Some(id) = name(b) {
                if defs.insert(id, b.text_range().start()).is_some() {
                    out.gaps.insert("duplicate");
                }
            } else {
                out.gaps.insert("pattern");
            }
        }
        let acts: BTreeSet<_> = root
            .descendants()
            .filter(|n| n.kind() == K::ActDeclaration)
            .filter_map(|n| token(&n.first_child()?, K::Identifier))
            .collect();

        for n in root.descendants() {
            if let Some(sigil) = token(&n, K::SigilIdentifier) {
                out.gaps.insert(if sigil.starts_with(['&', '$']) {
                    "reference"
                } else {
                    "sigil"
                });
            }
            let tag = match n.kind() {
                K::Root
                | K::OperatorChain
                | K::BindingHeader
                | K::BindingBody
                | K::Pattern
                | K::IdentifierPattern
                | K::PatternMlApplicationTail => continue,
                K::BindingStatement if n.children().any(|n| n.kind() == K::BindingBody) => {
                    let outer = n.parent().is_some_and(|p| p.kind() == K::Root);
                    out.possible.insert(if outer { "bind" } else { "letE" });
                    if !outer {
                        out.gaps.insert("local_block");
                    }
                    if n.first_child().is_some_and(|h| {
                        h.descendants().any(|t| {
                            matches!(t.kind(), K::PatternCallTail | K::PatternMlApplicationTail)
                        })
                    }) {
                        out.possible.insert("lam");
                    }
                    continue;
                }
                K::LambdaExpression => {
                    out.possible.insert("lam");
                    if token(&n, K::Identifier).is_none()
                        || n.children().any(|p| p.kind() != K::OperatorChain)
                    {
                        out.gaps.insert("pattern");
                    }
                    continue;
                }
                K::IdentifierExpression => {
                    out.identifier(&n, &defs, &acts, &mut edges);
                    continue;
                }
                K::IntegerLiteral | K::StringLiteral | K::FloatLiteral => {
                    out.possible.insert("lit");
                    "primitive"
                }
                K::ParenthesizedExpression => {
                    match n.children().count() {
                        0 => {
                            out.possible.insert("lit");
                        }
                        1 if token(&n, K::Comma).is_none() => (),
                        2 => {
                            out.possible.insert("pair");
                        }
                        _ => {
                            out.gaps.insert("tuple_arity");
                        }
                    }
                    continue;
                }
                K::MlArgument => {
                    out.possible.insert("app");
                    continue;
                }
                K::CallTail | K::ColonApplicationTail => {
                    out.possible.insert("app");
                    "call_lowering"
                }
                K::FieldTail => {
                    if let Some(index) = token(&n, K::Integer) {
                        match index.as_str() {
                            "0" => {
                                out.possible.insert("fst");
                            }
                            "1" => {
                                out.possible.insert("snd");
                            }
                            _ => (),
                        }
                        "projection"
                    } else {
                        "field_or_method"
                    }
                }
                K::CatchExpression => {
                    out.possible.insert("handler");
                    "capture"
                }
                K::BracketRow | K::EffectRowType => {
                    out.possible.insert("row");
                    "row_annotation"
                }
                K::ActDeclaration => "act_signature",
                K::CatchArm if n.children().filter(|x| x.kind() == K::Pattern).count() > 1 => {
                    out.possible.insert("resume_binder");
                    continue;
                }
                K::CatchArm
                | K::CatchArmSeparator
                | K::CatchBlock
                | K::CatchScrutinee
                | K::CaseArm
                | K::CaseArmSeparator
                | K::CaseBlock
                | K::CaseScrutinee
                | K::Condition
                | K::IfArm
                | K::ElseArm => continue,
                K::CatchGuard | K::CaseGuard => "guard",
                K::IfExpression | K::PostfixIfExpression | K::CaseExpression => "decision",
                K::ForStatement | K::ForIterable => "loop",
                K::ForLabel | K::CaseLabel | K::CatchLabel => "label",
                kind => match gap(kind, &n) {
                    Some(tag) => tag,
                    None => continue,
                },
            };
            out.gaps.insert(tag);
        }
        // Cycles here are syntactic possibilities, not resolved SCCs.
        for id in edges.keys() {
            let mut stack = vec![id];
            let mut seen = BTreeSet::new();
            while let Some(from) = stack.pop() {
                if seen.insert(from)
                    && let Some(targets) = edges.get(from)
                {
                    if targets.contains(id) {
                        out.gaps.insert("recursion");
                        break;
                    }
                    stack.extend(targets)
                }
            }
        }
        out
    }
}

// A new node kind is a gap until its meaning is checked.
fn gap(kind: K, n: &Node) -> Option<&'static str> {
    let tag = match kind {
        K::InfixOperatorUse
        | K::PrefixOperatorUse
        | K::SuffixOperatorUse
        | K::NullfixOperatorUse => match n.text().to_string().trim() {
            "+" | "-" | "*" | "/" => "arithmetic",
            "==" | "<" | ">" => "comparison",
            "return" | "last" | "next" | "redo" => "label",
            "not" | "and" | "or" => "decision",
            "fail" => "error",
            _ => "operator",
        },
        K::PathTail => "path",
        K::UseDeclaration | K::ModDeclaration | K::TestModuleMarker => "module",
        K::StructDeclaration | K::StructField => "struct",
        K::EnumDeclaration | K::EnumVariant => "enum",
        K::ErrorDeclaration => "error",
        K::TypeDeclaration => "type_declaration",
        K::RoleDeclaration
        | K::ImplDeclaration
        | K::ImplDescription
        | K::WhereClause
        | K::DerivesClause => "role",
        K::CastDeclaration | K::CastPattern | K::CastTarget | K::CastBody => "cast",
        K::ListExpression | K::ListExpressionSpreadItem | K::IndexTail | K::IndexItem => {
            "list_or_index"
        }
        K::NamedRecordType
        | K::RecordPattern
        | K::RecordExpressionSpreadItem
        | K::ProjectionRecordTail => "record",
        K::BracedStatementBlockExpression => "record_or_block",
        K::AssignmentTail => "assignment",
        K::IndentedStatementBlock | K::BlockStatementSeparator => "local_block",
        K::PatternFieldTail => "method_definition",
        K::ParenthesizedPattern
        | K::PatternCallTail
        | K::PatternPathTail
        | K::PatternAliasTail
        | K::PatternAlternationTail
        | K::SymbolPattern
        | K::ListPattern
        | K::RangePattern
        | K::IntegerPattern => "pattern",
        K::TypeExpression
        | K::TypeAnnotationTail
        | K::PatternTypeAnnotation
        | K::TypeArrowTail
        | K::TypeApplyArgument
        | K::TypePathTail
        | K::ParenthesizedTypeGroup => "annotation",
        K::ForallType | K::ForallTypeBinder => "rank",
        K::StringInterpolation | K::StringInterpolationBody => "interpolation",
        K::RuleExpression | K::RuleLiteral => "rule",
        K::DocCommentDeclaration | K::YmDoc => "yumark",
        K::SymbolExpression | K::PolymorphicVariantType => "variant",
        K::Missing | K::Error | K::Invalid | K::NestingTooDeep => "syntax",
        K::BindingStatement => "declaration_only",
        K::Statement
        | K::ExpressionDelimitedSeparator
        | K::StringEscape
        | K::DeclarationCompanion
        | K::DeclarationCompanionIndentedBody
        | K::DeclarationTypeParameterList => return None,
        K::OperatorHeader | K::OperatorName | K::BindingPower => "operator",
        K::WithBodyTail => "with",
        K::UseTree
        | K::UsePath
        | K::UseGlob
        | K::UseVersion
        | K::UseQualifiers
        | K::UseGroup
        | K::UseExclusion
        | K::UseAlias
        | K::RuleItem
        | K::RuleCapture
        | K::RuleSequence
        | K::RuleAlternation
        | K::RuleBody
        | K::RuleLazyCapture
        | K::RuleLiteralInterpolation
        | K::RuleQuantifier
        | K::RecordPatternField
        | K::RecordPatternSpreadItem
        | K::TypeRecordField
        | K::NamedRecordTypeClose
        | K::ListPatternSpreadItem
        | K::PolymorphicVariantTag
        | K::PolymorphicVariantPayload
        | K::YmInlineRef
        | K::YmParagraph => return None,
        _ => "other",
    };
    Some(tag)
}

fn analyze(source: Arc<str>, env: &Arc<SyntaxEnvironment>) -> Features {
    let header = Arc::new(scan_header(source.clone()));
    let parsed = parse_file(source, header, env.clone());
    let mut out = Features::inventory(&Node::new_root(parsed.green().clone()));
    if !parsed.structural_recoveries().is_empty()
        || !parsed.syntax_diagnostics().is_ok_and(|v| v.is_empty())
    {
        out.gaps.insert("syntax");
    }
    out
}

fn walk(
    base: &Path,
    dir: &Path,
    env: &Arc<SyntaxEnvironment>,
    out: &mut impl Write,
) -> io::Result<()> {
    let mut entries = fs::read_dir(dir)?.collect::<io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let ty = entry.file_type()?;
        if ty.is_dir() {
            walk(base, &path, env, out)?;
        } else if ty.is_file() && path.extension().is_some_and(|ext| ext == "yu") {
            let key = path
                .strip_prefix(base)
                .unwrap()
                .to_str()
                .filter(|s| !s.contains(['\t', '\n', '\r']))
                .ok_or_else(|| io::Error::other("invalid TSV path"))?;
            let row = analyze(fs::read_to_string(&path)?.into(), env);
            let join = |tags: &Tags| tags.iter().copied().collect::<Vec<_>>().join(",");
            writeln!(
                out,
                "{}\t{}\t{}\t{}",
                key,
                row.status(),
                join(&row.possible),
                join(&row.gaps)
            )?;
        }
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let path = env::args_os()
        .nth(1)
        .ok_or_else(|| io::Error::other("usage: census_features CORPUS"))?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(out, "file\tstatus\tpossible\tgaps")?;
    walk(path.as_ref(), path.as_ref(), &standard(), &mut out)?;
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inspect(source: &str) -> Features {
        analyze(source.into(), &standard())
    }

    #[test]
    fn closed_direct_grammar_requires_a_tail_and_bound_names() {
        let row = inspect("my id x = x\nid ((), ())");
        assert_eq!(row.status(), "candidate");
        assert_eq!(
            row.possible,
            Tags::from(["app", "bind", "lam", "lit", "pair", "var"])
        );
        assert_eq!(
            inspect("our compose f g x = f (g x)").gaps,
            Tags::from(["no_tail"])
        );
        assert!(inspect("not_bound ()").gaps.contains("name"));
        assert_eq!(inspect("my x = (").status(), "parse_error");
    }

    #[test]
    fn no_support_is_inferred_from_names_or_trivia() {
        let row = inspect("// role f x = catch ...\n\"a + b and std::time::clock::now()\"");
        assert_eq!(row.gaps, Tags::from(["primitive"]));
        assert_eq!(inspect("my f f = f\nf").status(), "candidate");
        let row = inspect("my f x = g x\nmy g y = f y\nf ()");
        assert!(row.gaps.contains("recursion"));
        assert!(row.gaps.contains("forward"));
    }

    #[test]
    fn claims_stop_at_unresolved_boundaries() {
        let row = inspect("act ask: our get: () -> int\ncatch ask::get(): ask::get(), k -> k 1");
        assert!(
            row.possible
                .is_superset(&Tags::from(["handler", "resume_binder", "request"]))
        );
        assert!(
            row.gaps
                .is_superset(&Tags::from(["capture", "act_signature", "primitive"]))
        );
        assert!(
            inspect("if true: 1 + 2 else: std::time::clock::now()")
                .gaps
                .is_superset(&Tags::from(["decision", "arithmetic", "host"]))
        );
        assert!(
            inspect("role Eq 'a: our x.eq: 'a -> bool")
                .gaps
                .contains("role")
        );
    }
}
