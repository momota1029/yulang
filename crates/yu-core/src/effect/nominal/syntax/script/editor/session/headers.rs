//! CheckedPrefix.step and CheckedPrefix.edit. Keep imports and
//! headers at their ordinals. Editing a private function body can
//! preserve the independent programs, never the entry's results.
use super::super::super::rows::CheckedHeaders;
use super::super::super::same_tree;
use super::*;
use rowan::{GreenNode, NodeOrToken};

pub(in super::super) struct Revision {
    input: Input,
    pub pass: CheckedHeaders,
}

struct Input {
    environment: Environment,
    functions: Vec<(usize, Node)>,
}

#[derive(PartialEq, Eq)]
struct Environment {
    path: PathBuf,
    declarations: Vec<(usize, Spelling)>,
    sources: Vec<(Node, syntax::SourceFile)>,
    programs: Vec<syntax::prelude::ScriptModule>,
    local_libraries: Vec<&'static str>,
    libraries: std::collections::BTreeSet<&'static str>,
    features: [bool; 16],
}

impl Input {
    // Unlike a bundled program, a child module can read its parent's
    // private bindings. Also exclude entry initializer slots and any
    // change to visibility, parameters, result annotations or ordinals.
    fn body_edit(&self, old: &Self) -> bool {
        fn private_header(item: &Node) -> Option<Node> {
            let header = item.first_child()?;
            let binder = header.first_child()?.first_child()?;
            (tokens(&header).next()?.kind() == K::MyKw
                && binder.kind() == K::IdentifierPattern
                && syntax::plain_identifier(&binder).is_some())
            .then_some(header)
        }
        !self.functions.is_empty()
            && self.environment.sources.is_empty()
            && self
                .environment
                .declarations
                .iter()
                .all(|(_, spelling)| spelling.0.kind() == K::UseDeclaration.into())
            && self.functions.len() == old.functions.len()
            && self
                .functions
                .iter()
                .zip(&old.functions)
                .all(|((i, f), (j, g))| {
                    i == j
                        && private_header(f)
                            .zip(private_header(g))
                            .is_some_and(|(a, b)| same_tree(&a.green(), &b.green()))
                })
    }
}

impl Revision {
    // Only intern structurally identical subtrees of the newly parsed
    // entry. Rowan node identity includes the absolute offset. A shifted
    // or edited binding will therefore fail the subsequent input check.
    pub fn share_bindings(&self, surface: &mut Surface) {
        if self.input.functions.is_empty() && self.pass.literals().is_empty() {
            return;
        }
        let mut functions = self.input.functions.iter().peekable();
        let mut literals = self.pass.literals().iter().peekable();
        let green = surface.root.green();
        let root = GreenNode::new(
            green.kind(),
            green.children().enumerate().map(|(i, child)| {
                let saved = functions
                    .next_if(|(_, f)| f.index() == i)
                    .or_else(|| literals.next_if(|(_, f)| f.index() == i));
                if let Some((_, f)) = saved
                    && let NodeOrToken::Node(node) = child
                    && same_tree(&f.green(), node)
                {
                    return f.green().into_owned().into();
                }
                child.to_owned()
            }),
        );
        surface.root = Node::new_root(root);
    }

    pub fn begin(
        previous: Option<&Self>,
        path: &Path,
        source: &Surface,
        link: &Link,
    ) -> Option<Self> {
        // New surface flags must be accounted for here too.
        let Surface {
            root,
            sites,
            handlers,
            flow,
            args,
            float_rows,
            hdf5,
            read_stream,
            time,
            files,
            net,
            config,
            testing,
            math,
            math_type,
        } = source;
        // Catch arms, embedded files and anchor declarations can
        // affect earlier code. Surface already collected those facts.
        if link.flat
            || link.uses_typeset()
            || *handlers
            || !sites.anchors.is_empty()
            || !sites.embeds.is_empty()
        {
            return None;
        }
        let mut declarations = Vec::new();
        let mut functions = Vec::new();
        for (i, item) in root.children().enumerate() {
            let header = match item.kind() {
                K::UseDeclaration => item,
                K::BindingStatement if syntax::modules::function(&item) => {
                    functions.push((i, item));
                    continue;
                }
                // Linked literals also expose their value to the header
                // pass. Compare them after linked_literal classifies them.
                K::BindingStatement => item.first_child()?,
                K::OperatorChain | K::PostfixIfExpression | K::ForStatement => continue,
                _ => return None,
            };
            declarations.push((i, Spelling(header.green().into_owned())));
        }
        let environment = Environment {
            path: path.to_owned(),
            declarations,
            sources: link.sources.clone(),
            programs: sites.programs.clone(),
            local_libraries: sites.local_libraries.clone(),
            libraries: link.libraries.clone(),
            features: [
                sites.control_names,
                sites.case_blocks,
                sites.needs_pattern_checks,
                sites.parser_actions,
                *flow,
                *args,
                *float_rows,
                *hdf5,
                *read_stream,
                *time,
                *files,
                *net,
                *config,
                *testing,
                *math,
                *math_type,
            ],
        };
        let input = Input {
            environment,
            functions,
        };
        let mut pass = CheckedHeaders::default();
        if let Some(old) = previous.filter(|old| old.input.environment == input.environment) {
            if old.input.functions == input.functions {
                pass = old.pass.next();
            } else if input.body_edit(&old.input) {
                pass = old.pass.next();
                pass.edited_functions = input.functions.len();
            }
        }
        pass.entry_functions = !input.functions.is_empty();
        Some(Self { input, pass })
    }
}

struct Spelling(GreenNode);

impl PartialEq for Spelling {
    fn eq(&self, other: &Self) -> bool {
        same_tree(&self.0, &other.0)
    }
}

impl Eq for Spelling {}
