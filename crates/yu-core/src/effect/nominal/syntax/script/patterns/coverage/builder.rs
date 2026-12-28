//! §3b.3. Describe a default without executing it. A computation in
//! one position need not obscure the other fields of the product.
//! See Fresh.Effect.Packet.FieldMatch.Normal.Product.Build.sound.
use super::*;

pub(super) fn covers(d: &Driver<'_>, rhs: &Node, depth: usize, children: &[Test]) -> bool {
    let value = Builder::read(d, rhs);
    children.iter().all(|test| value.check(test, depth, rhs))
}

// 'open' denotes a spread whose unknown fields can win over any
// entries that follow it. Earlier explicit entries remain certain.
enum Builder {
    Record {
        fields: HashMap<String, Builder>,
        open: bool,
    },
    Tuple(Vec<Builder>),
    Bit(bool),
    Int(BigInt),
    Unknown,
}

impl Builder {
    fn read(d: &Driver<'_>, rhs: &Node) -> Self {
        let Ok(head) = single(rhs) else {
            // A signed integer has both an operator and a literal.
            return d.lib.integer(rhs).map_or(Self::Unknown, Self::Int);
        };
        match head.kind() {
            K::IntegerLiteral => d.lib.integer(rhs).map_or(Self::Unknown, Self::Int),
            K::IdentifierExpression if tokens(&head).count() == 1 => {
                match identifier(&head).as_deref() {
                    Ok("true") => Self::Bit(true),
                    Ok("false") => Self::Bit(false),
                    _ => Self::Unknown,
                }
            }
            K::ParenthesizedExpression if product::comma(&head) || head.first_child().is_none() => {
                Self::Tuple(head.children().map(|c| Self::read(d, &c)).collect())
            }
            K::ParenthesizedExpression => {
                single(&head).map_or(Self::Unknown, |n| Self::read(d, &n))
            }
            K::BracedStatementBlockExpression if product::record_literal(&head) => {
                let mut fields = HashMap::new();
                let mut open = false;
                for stmt in head
                    .children()
                    .filter(|s| s.kind() != K::BlockStatementSeparator)
                {
                    let Ok((key, item)) = product::entry(&stmt) else {
                        return Self::Unknown;
                    };
                    if let Some(key) = key {
                        // Even if an earlier spread wins, the later
                        // entry still guarantees the key is present.
                        fields.entry(key).or_insert_with(|| {
                            if open {
                                Self::Unknown
                            } else {
                                Self::read(d, &item)
                            }
                        });
                    } else if let Self::Record {
                        fields: base,
                        open: rest,
                    } = Self::read(d, &item)
                    {
                        for (k, v) in base {
                            fields.entry(k).or_insert(v);
                        }
                        open = rest;
                    } else {
                        open = true;
                    }
                }
                Self::Record { fields, open }
            }
            _ => Self::Unknown,
        }
    }

    fn check(&self, test: &Test, depth: usize, site: &Node) -> bool {
        if let Some(branches) = &test.alternatives {
            return branches
                .iter()
                .any(|case| case.iter().all(|t| self.check(t, depth, site)));
        }
        let path = &test.path[depth..];
        let mut value = self;
        for (i, key) in path.iter().enumerate() {
            let mut certain = true;
            value = match (value, key) {
                (Self::Record { fields, open }, Field::Name(name)) => match fields.get(name) {
                    Some(v) => v,
                    None if *open => {
                        certain = false;
                        &Self::Unknown
                    }
                    // A missing ancestor has its own test and skips
                    // all child columns, including this one.
                    None => return i + 1 < path.len() || test.absent,
                },
                (Self::Tuple(xs), Field::Index(j)) => match xs.get(*j) {
                    Some(v) => v,
                    None => return false,
                },
                (Self::Unknown, _) => {
                    certain = false;
                    &Self::Unknown
                }
                _ => return false,
            };
            if i + 1 == path.len() && matches!(key, Field::Name(_)) && !test.absent && !certain {
                return false;
            }
        }
        test.pattern.as_ref().is_none_or(|p| match value {
            Self::Int(n) => Probe::Int(n).accepts(p),
            Self::Bit(b) => Probe::Bit(*b).accepts(p),
            Self::Unknown => pattern::cover(site, std::iter::once((p, false))).is_ok(),
            _ => false,
        })
    }
}
