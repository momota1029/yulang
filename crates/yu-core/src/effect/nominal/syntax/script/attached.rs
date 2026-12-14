//! §6.2–4. An attached impl supplies the receiver implicitly. Check
//! field projections against the generic declaration once, before
//! substituting any concrete arguments (Impl.Program.Projection).
use super::super::{acts, children, declarations, roles};
use super::*;
use std::collections::HashSet;

mod arithmetic;
mod fold;
pub(super) use arithmetic::Arithmetic;
pub(in super::super) use arithmetic::num_contract;
pub(super) use fold::Item;
pub(in super::super) use fold::fold_contract;

#[derive(Default)]
pub(super) struct Catalog {
    pub aliases: super::super::aliases::Aliases,
    roles: HashMap<String, Role>,
    pub layouts: HashMap<String, Arc<Layout>>,
    pub projected_fields: HashSet<String>,
    // None records a collision, to be diagnosed at the method use.
    methods: HashMap<String, Option<String>>,
    fold: bool,
    pub index: bool,
    num: bool,
    traversals: HashMap<String, Option<fold::Plan>>,
}

type Projections = HashMap<String, String>;

#[derive(Clone, Copy, Debug)]
pub(super) enum Column {
    Parameter(usize),
    Fixed(Base),
}

#[derive(Clone, Debug)]
struct Dictionary {
    output: Column,
    bodies: Projections,
}

// The same selected entry supplies the associated type to the solver
// and the projection to the specializer. A collision poisons just one key.
#[derive(Clone, Debug)]
pub(super) struct Layout {
    pub id: usize,
    pub arity: usize,
    pub fields: Option<Vec<(String, Column)>>,
    entries: HashMap<(u64, Base), Option<Dictionary>>,
}

impl Layout {
    pub fn output(&self, role: u64, key: Base) -> Result<Column, Selection> {
        self.entries
            .get(&(role, key))
            .ok_or(Selection::Missing)?
            .as_ref()
            .map(|e| e.output)
            .ok_or(Selection::Ambiguous)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Selection {
    Missing,
    Ambiguous,
}

// One identity per declaration, shared by all of its methods. The first
// two demand identifiers are reserved for the standard Fold and Index.
#[derive(Debug, PartialEq, Eq, Hash)]
pub(super) struct Signature {
    pub id: u64,
    pub name: String,
    pub output: String,
}

pub(super) const FOLD: u64 = 0;
pub(super) const INDEX: u64 = 1;

struct Role {
    signature: Arc<Signature>,
    default: Option<Base>,
    methods: HashSet<String>,
}

impl Catalog {
    pub fn signature(&self, method: &str) -> Option<&Arc<Signature>> {
        Some(
            &self
                .roles
                .get(self.methods.get(method)?.as_ref()?)?
                .signature,
        )
    }

    pub fn index_method(&self, name: &str) -> bool {
        self.index
            && name == "index"
            && !self.methods.contains_key(name)
            && self
                .roles
                .get("Index")
                .is_none_or(|role| role.methods.contains(name))
    }

    pub fn declare(&mut self, node: &Node) -> Check<()> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = identifier(&head)?;
        if self.roles.contains_key(&name) {
            return Err(error(&head, Cause::Duplicate(name)));
        }
        let [owner, key] = children(&head, [K::TypeApplyArgument, K::TypeApplyArgument])?;
        let owner = parameter(&owner)?;
        let key = parameter(&key)?;
        if key == owner {
            return Err(error(&head, Cause::Duplicate(key)));
        }
        let (output, members) = roles::members(acts::statements(&block))?;
        let output = output.ok_or_else(|| unsupported(&head))?;
        let default = output
            .first_child()
            .map(|_| primitive(&self.aliases, &one(&output, K::TypeExpression)?))
            .transpose()?;
        let output = identifier(&output)?;
        let mut methods = HashSet::new();
        for (pat, body) in members {
            let [x, field, anno] = children(
                &pat,
                [
                    K::IdentifierPattern,
                    K::PatternFieldTail,
                    K::PatternTypeAnnotation,
                ],
            )?;
            let sig = one(&anno, K::TypeExpression)?;
            let result = one(&one(&sig, K::TypeArrowTail)?, K::TypeExpression)?;
            if body.is_some()
                || owner.strip_prefix('\'') != Some(&identifier(&x)?)
                || acts::variable(&sig)? != key
                || result.first_child().is_some()
                || identifier(&result)? != output
            {
                return Err(unsupported(&pat));
            }
            let method = identifier(&field)?;
            if !methods.insert(method.clone()) {
                return Err(error(&field, Cause::Duplicate(method)));
            }
            self.methods
                .entry(method)
                .and_modify(|slot| *slot = None)
                .or_insert_with(|| Some(name.clone()));
        }
        let signature = Arc::new(Signature {
            id: INDEX + 1 + self.roles.len() as u64,
            name: name.clone(),
            output,
        });
        self.roles.insert(
            name,
            Role {
                signature,
                default,
                methods,
            },
        );
        Ok(())
    }

    pub fn attach(&mut self, owner: &str, fields: &Shape, node: &Node) -> Check<()> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = identifier(&head)?;
        if self.fold && name == "Fold" && !self.roles.contains_key(&name) {
            if head.first_child().is_some() {
                return Err(unsupported(&head));
            }
            return self.attach_fold(owner, fields, &block, &fields.vars);
        }
        // Use the standard Index signature checked in build/index.rs
        // unless a declaration in this module already owns the name.
        if self.index && name == "Index" && !self.roles.contains_key(&name) {
            self.roles.insert(
                name.clone(),
                Role {
                    methods: HashSet::from(["index".into()]),
                    signature: Arc::new(Signature {
                        id: INDEX,
                        name: name.clone(),
                        output: "value".into(),
                    }),
                    default: None,
                },
            );
        }
        let role = self
            .roles
            .get_mut(&name)
            .ok_or_else(|| error(&head, Cause::Unknown(name)))?;
        let (input, named) = roles::inputs(&head)?;
        let key = primitive(&self.aliases, &input)?;
        let (decl, members) = roles::members(acts::statements(&block))?;
        if named.is_some() && decl.is_some() {
            return Err(error(
                &head,
                Cause::Duplicate(role.signature.output.clone()),
            ));
        }
        let out = if let Some(ty) = named.or(decl) {
            let label = identifier(&ty)?;
            if label != role.signature.output {
                return Err(error(&ty, Cause::Unknown(label)));
            }
            result_type(&self.aliases, &one(&ty, K::TypeExpression)?)?
        } else {
            ResultType::Atom(
                role.default
                    .ok_or_else(|| error(&head, Cause::Unknown(role.signature.output.clone())))?,
            )
        };
        let mut bodies = Projections::new();
        for (pat, rhs) in members {
            let [this, method, arg] = children(
                &pat,
                [
                    K::IdentifierPattern,
                    K::PatternFieldTail,
                    K::PatternMlApplicationTail,
                ],
            )?;
            let receiver = identifier(&this)?;
            let arg = one(&one(&arg, K::Pattern)?, K::IdentifierPattern)?;
            if identifier(&arg)? == receiver || receiver == "_" {
                return Err(unsupported(&pat));
            }
            let label = identifier(&method)?;
            if !role.methods.contains(&label) {
                return Err(error(&method, Cause::Unknown(label)));
            }
            let body = rhs.ok_or_else(|| unsupported(&pat))?;
            let [base, field] = children(&body, [K::IdentifierExpression, K::FieldTail])?;
            if identifier(&base)? != receiver {
                return Err(unsupported(&body));
            }
            let name = identifier(&field)?;
            let ty = fields
                .types
                .get(&name)
                .ok_or_else(|| error(&field, Cause::Unknown(name.clone())))?;
            if result_type(&self.aliases, ty)? != out {
                return Err(mismatch(&field));
            }
            if bodies.insert(label.clone(), name).is_some() {
                return Err(error(&method, Cause::Duplicate(label)));
            }
        }
        if bodies.len() != role.methods.len() {
            return Err(error(&head, Cause::InvalidConstruction));
        }
        let column = |ty| match ty {
            ResultType::Atom(b) => Column::Fixed(b),
            ResultType::Param(name) => Column::Parameter(fields.vars[&name]),
        };
        let id = self.layouts.len();
        let layout = self.layouts.entry(owner.to_owned()).or_insert_with(|| {
            self.projected_fields
                .extend(fields.ordered.iter().map(|(name, _)| name.clone()));
            Arc::new(Layout {
                id,
                arity: fields.vars.len(),
                fields: fields
                    .ordered
                    .iter()
                    .map(|(name, _)| {
                        let ty = result_type(&self.aliases, &fields.types[name]).ok()?;
                        Some((name.clone(), column(ty)))
                    })
                    .collect(),
                entries: HashMap::new(),
            })
        });
        Arc::make_mut(layout)
            .entries
            .entry((role.signature.id, key))
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Dictionary {
                output: column(out),
                bodies,
            }));
        Ok(())
    }

    pub fn has(&self, method: &str) -> bool {
        self.methods.contains_key(method)
    }

    pub fn select(&self, owner: &str, method: &str, key: Data, site: &Node) -> Check<&str> {
        let ambiguous = || error(site, Cause::Ambiguous(method.into()));
        let role = if self.index_method(method) {
            "Index"
        } else {
            self.methods
                .get(method)
                .ok_or_else(|| error(site, Cause::Unknown(method.into())))?
                .as_deref()
                .ok_or_else(ambiguous)?
        };
        let Data::Scalar(base, _) = key else {
            return Err(unsupported(site));
        };
        let id = self
            .roles
            .get(role)
            .ok_or_else(|| error(site, Cause::Unknown(role.into())))?
            .signature
            .id;
        let selected = self
            .layouts
            .get(owner)
            .and_then(|layout| layout.entries.get(&(id, base)))
            .ok_or_else(|| error(site, Cause::Unknown(role.into())))?
            .as_ref()
            .ok_or_else(ambiguous)?;
        selected
            .bodies
            .get(method)
            .map(String::as_str)
            .ok_or_else(|| error(site, Cause::Unknown(method.into())))
    }
}

// Keep declaration order for field checks and conversions. Several
// bare occurrences of a parameter contribute to the same lower bound.
pub(super) struct Shape {
    vars: HashMap<String, usize>,
    pub ordered: Vec<(String, Option<Node>)>,
    types: HashMap<String, Node>,
}

impl Shape {
    pub fn read(node: &Node) -> Check<Self> {
        let vars = node
            .children()
            .find(|n| n.kind() == K::DeclarationTypeParameterList)
            .map(|n| declarations::parameters(&n))
            .transpose()?
            .unwrap_or_default();
        let mut ordered = Vec::new();
        let mut types = HashMap::new();
        for field in node.children().filter(|n| n.kind() == K::StructField) {
            let name = identifier(&field)?;
            let ty = one(&field, K::TypeExpression)?;
            if types.insert(name.clone(), ty.clone()).is_some() {
                return Err(error(&field, Cause::Duplicate(name)));
            }
            let check = if ty.first_child().is_none()
                && let Ok(id) = acts::variable(&ty)
            {
                if !vars.contains_key(&id) {
                    return Err(error(&ty, Cause::Unknown(id)));
                }
                None
            } else {
                Some(ty)
            };
            ordered.push((name, check));
        }
        Ok(Self {
            ordered,
            types,
            vars,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
enum ResultType {
    Param(String),
    Atom(Base),
}

fn parameter(arg: &Node) -> Check<String> {
    let ty = one(arg, K::TypeExpression)?;
    if ty.first_child().is_some() {
        return Err(unsupported(&ty));
    }
    acts::variable(&ty)
}

fn result_type(aliases: &super::super::aliases::Aliases, ty: &Node) -> Check<ResultType> {
    if ty.first_child().is_none()
        && let Ok(id) = acts::variable(ty)
    {
        return Ok(ResultType::Param(id));
    }
    Ok(ResultType::Atom(primitive(aliases, ty)?))
}

fn primitive(aliases: &super::super::aliases::Aliases, ty: &Node) -> Check<Base> {
    if ty.first_child().is_some() {
        return Err(unsupported(ty));
    }
    aliases
        .primitive(&identifier(ty)?)
        .ok_or_else(|| unsupported(ty))
}
