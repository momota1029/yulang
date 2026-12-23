//! CheckedPrefix.step. The edited tail may contain observations and
//! computed bindings. Keep every header and import at its ordinal.
//! The solver also checks the identity of each definition before use.
use super::super::super::rows::CheckedHeaders;
use super::*;
use rowan::{GreenNode, GreenNodeData, NodeOrToken};

pub(in super::super) struct Revision {
    input: Input,
    pub pass: CheckedHeaders,
}

#[derive(PartialEq, Eq)]
struct Input {
    path: PathBuf,
    declarations: Vec<(usize, Spelling)>,
    functions: Vec<(usize, Node)>,
    sources: Vec<(Node, syntax::SourceFile)>,
    features: [bool; 13],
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
        let input = Input {
            path: path.to_owned(),
            declarations,
            functions,
            sources: link.sources.clone(),
            features: [
                sites.control_names,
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
        let mut pass = previous
            .filter(|old| old.input == input)
            .map(|old| old.pass.next())
            .unwrap_or_default();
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

// Derived GreenNode equality recurses through the entire tree. Keep
// just the current pair of paths for deep bodies and patterns.
fn same_tree(left: &GreenNodeData, right: &GreenNodeData) -> bool {
    use NodeOrToken::{Node, Token};
    let mut path = smallvec::SmallVec::<[_; 8]>::new();
    let mut pair = (left, right);
    loop {
        let (a, b) = pair;
        if a.kind() != b.kind()
            || a.text_len() != b.text_len()
            || a.children().len() != b.children().len()
        {
            return false;
        }
        path.push(a.children().zip(b.children()));
        loop {
            let Some(kids) = path.last_mut() else {
                return true;
            };
            match kids.next() {
                Some((Node(a), Node(b))) => {
                    pair = (a, b);
                    break;
                }
                Some((Token(a), Token(b))) if a == b => {}
                Some(_) => return false,
                None => {
                    path.pop();
                }
            }
        }
    }
}
