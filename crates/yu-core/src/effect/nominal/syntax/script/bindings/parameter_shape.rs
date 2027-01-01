//! Retain the checked path so an editor session can release the extra
//! Rowan cursors for ordinary parameters. Reopen these in constant time
//! without repeating shape validation.
use super::{BindingShape, K, Node};

#[derive(Clone)]
pub(in super::super) enum ParameterShape {
    Unsupported,
    Direct,
    Annotated,
    // Parentheses and aliases may require more than the two paths
    // above. Reopen them with the original reader instead of storing
    // a pointer-sized payload in every parameter.
    General,
}

impl ParameterShape {
    pub(super) fn record(node: &Node, shape: Option<&BindingShape>) -> Self {
        let Some(shape) = shape else {
            return Self::Unsupported;
        };
        if shape.aliases.is_empty() && shape.head.parent().as_ref() == Some(node) {
            if shape.annotation.is_none() {
                return Self::Direct;
            }
            // An ignored alias may follow the annotation.
            if node
                .green()
                .children()
                .rev()
                .find_map(rowan::NodeOrToken::into_node)
                .is_some_and(|tail| tail.kind() == K::PatternTypeAnnotation.into())
            {
                return Self::Annotated;
            }
        }
        Self::General
    }

    pub(in super::super) fn open(&self, node: &Node) -> Option<BindingShape> {
        let annotation = match self {
            Self::Unsupported => return None,
            Self::General => return BindingShape::read_parameter(node).ok(),
            Self::Direct => None,
            Self::Annotated => Some(node.last_child()?.first_child()?),
        };
        Some(BindingShape {
            head: node.first_child()?,
            annotation,
            aliases: Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Cause, Param, Prelude, bare_parameter};
    use super::*;

    #[test]
    fn bare_parameters_keep_stage_names_and_duplicate_sites() {
        let lib = Prelude::standard().unwrap();
        let root = lib
            .parse("my f(x,_,true,false,y:int,(z as name)) = x".into())
            .unwrap();
        let group = root
            .descendants()
            .find(|n| n.kind() == K::PatternCallTail)
            .unwrap();
        let params: Vec<_> = group.children().collect();
        let names: Vec<_> = params.iter().filter_map(bare_parameter).collect();
        assert_eq!(names, ["x", "_"]);
        for param in params {
            assert!(bare_parameter(&param.clone_for_update()).is_none());
        }

        for source in ["our f(x:int,x)=x\n0", "our f(x,x:int)=x\n0"] {
            let issue = lib.check_at(source.into(), None, true).unwrap_err();
            let second = source.match_indices('x').nth(1).unwrap().0;
            assert_eq!(issue.cause, Cause::Duplicate("x".into()));
            assert_eq!(issue.range, second..second + 1);
        }
    }

    #[test]
    fn reopening_keeps_the_original_parameter_sites_and_aliases() {
        let lib = Prelude::standard().unwrap();
        let mut paths = [false; 4];
        for text in [
            "my f x = x",
            "my f (x:int) = x",
            "my f ((x,y) as both) = both",
            "my f ((x as y):int) = y",
            "my f ((x:int) as _) = x",
            "my f (x, (y as z)) = z",
            "my f ((x):int) = x",
            "my f (x:list int) = x",
        ] {
            let root = lib.parse(text.into()).unwrap();
            for pat in root.descendants().filter(|n| n.kind() == K::Pattern) {
                let Param::Pattern {
                    node, effective, ..
                } = Param::read(pat)
                else {
                    continue;
                };
                paths[match &effective {
                    ParameterShape::Direct => 0,
                    ParameterShape::Annotated => 1,
                    ParameterShape::General => 2,
                    ParameterShape::Unsupported => 3,
                }] = true;
                let parts = |shape: BindingShape| (shape.head, shape.annotation, shape.aliases);
                let expected = BindingShape::read_parameter(&node).ok().map(parts);
                assert_eq!(effective.open(&node).map(parts), expected, "{text}");
                assert_eq!(effective.clone().open(&node).map(parts), expected, "{text}");
            }
        }
        assert_eq!(paths, [true; 4]);
    }
}
