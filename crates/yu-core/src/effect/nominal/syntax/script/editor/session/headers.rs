//! CheckedPrefix.step. The edited tail may contain observations and
//! computed bindings. Keep every header and import at its ordinal.
//! The solver also checks the identity of each definition before use.
use super::super::super::rows::CheckedHeaders;
use super::*;

pub(in super::super) struct Revision {
    input: Input,
    pub pass: CheckedHeaders,
}

#[derive(PartialEq, Eq)]
struct Input {
    path: PathBuf,
    declarations: Vec<(usize, rowan::GreenNode)>,
    sources: Vec<(Node, syntax::SourceFile)>,
    features: [bool; 11],
}

impl Revision {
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
        for (i, item) in root.children().enumerate() {
            let header = match item.kind() {
                K::UseDeclaration => item,
                // Linked literals also expose their value to the header
                // pass. linked_headers excludes them after classification.
                K::BindingStatement if !syntax::modules::function(&item) => item.first_child()?,
                K::OperatorChain | K::PostfixIfExpression | K::ForStatement => continue,
                _ => return None,
            };
            declarations.push((i, header.green().into_owned()));
        }
        let input = Input {
            path: path.to_owned(),
            declarations,
            sources: link.sources.clone(),
            features: [
                sites.control_names,
                *flow,
                *args,
                *float_rows,
                *time,
                *files,
                *net,
                *config,
                *testing,
                *math,
                *math_type,
            ],
        };
        let pass = previous
            .filter(|old| old.input == input)
            .map(|old| old.pass.next())
            .unwrap_or_default();
        Some(Self { input, pass })
    }
}
