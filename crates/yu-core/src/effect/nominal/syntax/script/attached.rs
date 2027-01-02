//! §6.2–4. An attached impl supplies the receiver implicitly. Check
//! each member against the open signature before substituting the
//! caller’s concrete arguments (ScriptMethodBody, Impl.Program.Projection).
use super::super::{access::RoleAccess, acts, children, declarations, roles};
use super::*;
use std::collections::HashSet;

mod application;
mod arithmetic;
mod closed;
mod columns;
mod command;
mod conditions;
mod contract;
mod defaults;
mod derive;
mod equality;
mod variants;
pub(super) use equality::EqualityBody;
pub(super) use variants::ParameterField;
pub(super) mod evidence;
#[cfg(test)]
pub(super) mod output_replay;
mod row_bounds;
pub(super) use conditions::{BindingPremises, Conditions, Need, PremiseKey, Upper};
pub(super) use contract::{Command, Contract};
pub(super) use evidence::{InputKey, Output, Row};
mod fold;
mod implementation;
mod inherited;
mod receivers;
mod render;
mod universal;
pub(super) use receivers::UnaryTable;
pub(super) use render::TextMember;
pub(super) use universal::{FixedReceiver, Implementations};
mod premises;
mod projections;
pub(super) use premises::Dependency;
use projections::{Projection, TypeRoles};
#[cfg(test)]
mod recursive;
#[cfg(test)]
pub(super) mod table;
pub(super) use arithmetic::Arithmetic;
pub(in super::super) use arithmetic::operator_contract;
pub(in super::super) use fold::fold_contract;
pub(super) use fold::{FoldType, Item, Traversal};

// The keyword of a member stands before its pattern.
fn member_access(pattern: &Node, bands: &Bands) -> Access {
    pattern
        .parent()
        .map_or(Access::Open, |header| Access::declared(&header, bands))
}

// One shared index for the solver. Layouts contain declaration IDs only,
// so a role returning its own receiver does not create an Arc cycle.
pub(super) type OutputLayouts = Rc<HashMap<usize, (Arc<str>, Arc<Layout>)>>;

#[derive(Default)]
pub(super) struct Catalog {
    pub kinds: kinds::Registry,
    pub results: result_members::Catalog,
    pub outputs: Option<OutputLayouts>,
    pub scalar_methods: ScalarMethods,
    pub aliases: super::super::aliases::Aliases,
    // The structures that types of a program of several modules name.
    pub annotations: Rc<HashMap<Node, super::super::modules::StructureAnnotation>>,
    roles: HashMap<String, Role>,
    type_roles: TypeRoles,
    pub bodies: Vec<Rc<Body>>,
    pub layouts: HashMap<String, Arc<Layout>>,
    // Declaration IDs are dense. Keep only names here so later impl
    // collection can still update a layout in place.
    layout_names: Vec<Arc<str>>,
    pub projected_fields: HashSet<String>,
    pub bands: Bands,
    // Every role with a member of this name. A collision between those
    // that a use can see is diagnosed there.
    methods: super::super::modules::NameMap<Vec<String>>,
    fold: bool,
    pub standard_display: bool,
    pub index: bool,
    num: bool,
    cmp: bool,
    pub equalities: HashMap<String, Rc<EqualityBody>>,
    pub variants: HashMap<Tag, String>,
    pub parameter_fields: HashMap<crate::effect::nominal::Key, Rc<[ParameterField]>>,
    pub sums: HashMap<String, Arc<Layout>>,
    pub list_keys: bool,
    pub option_owner: Option<usize>,
    traversals: HashMap<String, Option<fold::Plan>>,
    pub fold_bodies: Vec<Traversal>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
enum Method {
    Field(String),
    Computed(usize),
}

// Syntax belongs to the compile-time catalog only. Exported layouts
// contain plain indices so a scheme never retains a source buffer.
pub(super) struct Body {
    pub owner: String,
    pub receiver: String,
    pub argument: String,
    pub second: Option<String>,
    pub receiver_input: bool,
    pub ordinary: Option<Rc<effects::MethodArgument>>,
    pub input: Input,
    pub wrapper: Option<Rc<Command>>,
    pub output: Output,
    pub needs: Arc<[Need]>,
    pub projected: Vec<(usize, usize)>,
    pub declared: Arc<[rows::Operation]>,
    pub expr: Node,
    pub checked: std::cell::OnceCell<Calls>,
}

pub(super) enum UnaryArgs {
    None,
    One(Data),
    Pair(Data, Data),
}

#[derive(Clone)]
pub(super) enum PendingInput {
    Index,
    Key(Node, Option<Base>),
    Argument(Node),
    Pair(Node, Option<Rc<Data>>),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Input {
    Receiver(Base),
    Record(Arc<[String]>),
    List(Upper),
    Nominal,
    Key(InputKey),
    ScalarKey(Base, InputKey),
}

#[derive(Clone)]
pub(super) enum Calls {
    Delegate(Rc<application::Delegate>),
    Combine(Rc<application::Combine>),
    Leaf,
    Text(Rc<TextMember>),
    MayReenter,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Column {
    Parameter(usize),
    Fixed(Base),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
pub(super) struct Dictionary {
    pub output: Option<Output>,
    pub needs: Arc<[Need]>,
    pub rows: Arc<[Row]>,
    bodies: HashMap<String, Method>,
}

// A keyed dictionary on a scalar has no fields or type parameters.
// Keep its two input identities separate from nominal layout indices.
#[derive(Clone, Copy)]
enum Keyed<T> {
    Record(T),
    Scalar(Base),
}

type Entries = HashMap<(u64, InputKey), Option<Dictionary>>;

#[derive(Clone, Default)]
pub(super) struct ScalarMethods(Option<Rc<HashMap<Base, Entries>>>);

impl ScalarMethods {
    pub fn enabled(&self) -> bool {
        self.0.is_some()
    }

    pub fn has_receiver(&self, base: Base, role: u64) -> bool {
        self.0
            .as_ref()
            .and_then(|all| all.get(&base))
            .is_some_and(|entries| entries.keys().any(|&(id, _)| id == role))
    }

    fn entries(&mut self, base: Base) -> &mut Entries {
        Rc::make_mut(self.0.get_or_insert_with(Default::default))
            .entry(base)
            .or_default()
    }

    pub fn dictionary(
        &self,
        base: Base,
        role: u64,
        key: InputKey,
    ) -> Result<&Dictionary, Selection> {
        let entries = self
            .0
            .as_ref()
            .and_then(|all| all.get(&base))
            .ok_or(Selection::Missing)?;
        dictionary(entries, role, key)
    }
}

fn dictionary(entries: &Entries, role: u64, key: InputKey) -> Result<&Dictionary, Selection> {
    entries
        .get(&(role, key))
        .ok_or(Selection::Missing)?
        .as_ref()
        .ok_or(Selection::Ambiguous)
}

// The same selected entry supplies the associated type to the solver
// and the projection to the specializer. A collision poisons just one key.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
pub(super) struct Layout {
    pub id: usize,
    pub fold: Option<Arc<FoldType>>,
    pub arity: usize,
    pub recursive: bool,
    pub rows: Vec<bool>,
    pub arrows: bool,
    applied: bool,
    list_slots: Vec<Vec<String>>,
    // Parameters under a standard container may be shared by several
    // fields. A path crossing any list carries an invariant center.
    collection_invariance: Vec<bool>,
    // An arrow consumes the same parameter a data field supplies.
    negative_inputs: Vec<bool>,
    equality: Option<derive::Equality>,
    pub debug: Option<DebugPlan>,
    pub positional: bool,
    pub equality_needs: Option<Vec<usize>>,
    pub fields: Option<Vec<(String, Column)>>,
    parameters: Vec<Vec<String>>,
    pub(super) repeated: bool,
    // An associated output on the receiver is independent of the key.
    projected: HashMap<u64, Upper>,
    entries: Entries,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
pub(super) enum DebugPlan {
    Structural,
    Via(String),
}

impl Layout {
    // Only a fully column-described shape uses this parameter directly as
    // the type of a stored field. Other layouts can index parameters below
    // containers or omit unconstrained formals.
    pub fn has_direct_value_parameter(&self, slot: usize) -> bool {
        self.fields.is_some()
            && self.rows.get(slot) == Some(&false)
            && self
                .parameters
                .get(slot)
                .is_some_and(|fields| !fields.is_empty())
    }

    pub fn has_list_slots(&self) -> bool {
        !self.list_slots.is_empty()
    }

    pub fn nested(&self) -> bool {
        self.applied
            || self.arrows
            || self.rows.contains(&true)
            || !self.collection_invariance.is_empty()
    }

    pub fn stores_input(&self, slot: usize) -> bool {
        self.negative_inputs.get(slot) == Some(&true)
    }
    pub fn invariant_parameter(&self, slot: usize) -> bool {
        self.collection_invariance.get(slot) == Some(&true)
    }

    // The type arguments that determine storage must still be checked
    // when the module declares no conversions.
    pub fn has_invariant_arguments(&self) -> bool {
        self.arity != 0
            && (self.recursive
                || (0..self.arity).any(|i| self.invariant_parameter(i) || self.in_list(i)))
    }

    pub fn in_list(&self, slot: usize) -> bool {
        self.list_slots.get(slot).is_some_and(|xs| !xs.is_empty())
    }

    pub fn projected(&self, role: u64) -> Option<Upper> {
        self.projected.get(&role).copied()
    }

    pub fn dictionary(&self, role: u64, key: InputKey) -> Result<&Dictionary, Selection> {
        dictionary(&self.entries, role, key)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Selection {
    Open,
    Conflict,
    Missing,
    Ambiguous,
}

// One identity per declaration, shared by all of its methods. The first
// two demand identifiers are reserved for the standard Fold and Index.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum ReceiverKey {
    Scalar(Base),
    // Sorted names. The head binds one parameter per required field.
    Record(Arc<[String]>),
    List(Upper),
    Nominal(usize, Arc<str>),
}

impl ReceiverKey {
    fn name(&self) -> &str {
        match self {
            Self::Scalar(base) => base.name(),
            Self::List(_) => "list",
            Self::Record(_) => "record",
            Self::Nominal(_, name) => name,
        }
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct UnaryInstance {
    pub input: ReceiverKey,
    pub output: Option<Output>,
    pub rows: Arc<[Row]>,
    pub methods: Vec<(MemberSite, usize)>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Signature {
    pub id: u64,
    pub name: String,
    // Local associated output, or a projection from the receiver.
    // Both are absent for methods with concrete result signatures.
    pub output: Option<String>,
    pub projection: Option<Projection>,
    pub rows: Vec<String>,
    // A unary role selects on the receiver alone. Its immutable table
    // travels with the demand when an open scheme is instantiated.
    pub unary: Option<UnaryTable>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct MemberSite {
    pub name: String,
    pub range: std::ops::Range<usize>,
}

impl MemberSite {
    pub fn read(node: &Node) -> Option<Self> {
        if node.kind() == K::IndexTail {
            return Some(Self {
                name: "index".into(),
                range: usize::from(node.text_range().start())..usize::from(node.text_range().end()),
            });
        }
        let token = tokens(node).find(|t| t.kind() == K::Identifier)?;
        let span = token.text_range();
        Some(Self {
            name: token.text().to_owned(),
            range: usize::from(span.start())..usize::from(span.end()),
        })
    }
}

impl Signature {
    pub fn unary_error(
        &self,
        input: &ReceiverKey,
        member: &MemberSite,
        issue: Selection,
        site: &Node,
    ) -> Diagnostic {
        let method = member.name.clone();
        let cause = match issue {
            Selection::Ambiguous => Cause::AmbiguousImpl {
                candidates: self
                    .unary
                    .iter()
                    .flat_map(|table| table.candidates(input))
                    .flat_map(|d| &d.methods)
                    .filter(|(m, _)| m.name == method)
                    .map(|(m, _)| (format!("{}.{}", self.name, method), m.range.clone()))
                    .collect(),
                method,
            },
            Selection::Missing => Cause::MissingImpl {
                method,
                receiver: input.name().into(),
            },
            Selection::Open | Selection::Conflict => Cause::InconsistentTypes,
        };
        let mut issue = error(site, cause);
        issue.range = member.range.clone();
        issue
    }

    pub fn unary_instance(&self, input: &ReceiverKey) -> Result<&UnaryInstance, Selection> {
        self.unary.as_ref().ok_or(Selection::Missing)?.select(input)
    }
}

pub(super) const FOLD: u64 = 0;
pub(super) const INDEX: u64 = 1;

struct Role {
    access: RoleAccess,
    parents: inherited::Parents,
    signature: Arc<Signature>,
    instances: Vec<UnaryInstance>,
    default: Option<Base>,
    methods: HashMap<String, Contract>,
    defaults: Vec<defaults::Member>,
}

impl Catalog {
    // The console prefix checks std::core::fmt::Display.show : str and
    // installs its default say. Keep explicit dictionaries out of the
    // spelling table: the standard fallback must still work for scalars,
    // and an unrelated role's show must never satisfy a Display demand.
    fn open_display(&mut self, name: &str) {
        if name != "Display" || self.roles.contains_key(name) || self.type_roles.contains(name) {
            return;
        }
        let signature = Arc::new(Signature {
            id: INDEX + 1 + self.roles.len() as u64,
            name: name.into(),
            output: None,
            projection: None,
            rows: Vec::new(),
            unary: Some(UnaryTable::default()),
        });
        let show = Contract {
            value: Some(Base::Str),
            ..Default::default()
        };
        self.roles.insert(
            name.into(),
            Role {
                access: RoleAccess::Members(Access::Open),
                parents: Default::default(),
                signature,
                instances: Vec::new(),
                default: None,
                methods: HashMap::from([("show".into(), show)]),
                defaults: Vec::new(),
            },
        );
        self.standard_display = true;
    }

    pub fn display_for(&self, owner: &str) -> Option<&Arc<Signature>> {
        if !self.standard_display {
            return None;
        }
        let signature = &self.roles.get("Display")?.signature;
        // A colliding key is still a demand. The ordinary unary selector
        // reports its ambiguity with the source span at the call.
        self.layouts
            .get(owner)?
            .entries
            .contains_key(&(signature.id, InputKey::Unary))
            .then_some(signature)
    }

    fn visible_role(&self, name: &str, site: &Node) -> Option<&Role> {
        self.roles
            .get(name)
            .filter(|role| role.access.reaches(site, &self.bands))
    }

    // §2.2, §6.4. Both the role and its member must be visible at the
    // spelling. Do not check a resolved dictionary again at its caller.
    fn visible(&self, method: &str, site: &Node) -> impl Iterator<Item = (&Role, &Contract)> {
        self.methods
            .get(method)
            .into_iter()
            .flatten()
            .filter_map(move |name| {
                let role = self.visible_role(name, site)?;
                let contract = role.methods.get(method)?;
                contract
                    .access
                    .reaches(site, &self.bands)
                    .then_some((role, contract))
            })
    }

    pub fn signature(&self, method: &str, site: &Node) -> Option<(&Arc<Signature>, &Contract)> {
        let mut found = self.visible(method, site);
        let (role, contract) = found.next()?;
        found
            .next()
            .is_none()
            .then_some((&role.signature, contract))
    }

    pub(super) fn names_role(&self, name: &str) -> bool {
        self.roles.contains_key(name) || self.type_roles.contains(name)
    }

    pub fn needs_document_role(&self) -> bool {
        self.type_roles.has_block_output()
            && !self.roles.contains_key("Render")
            && !self.type_roles.contains("Render")
            && !self.methods.contains_key("render")
    }

    pub fn renderer(&self, method: &str, site: &Node) -> Option<(&Arc<Signature>, &Contract)> {
        let (name, field) = match method {
            "render_inline" => ("RenderInline", "inline"),
            "render_block" => ("RenderBlock", "block"),
            "render" => ("Render", "block"),
            _ => return None,
        };
        self.signature(method, site).filter(|(role, _)| {
            role.name == name
                && role
                    .projection
                    .as_ref()
                    .is_some_and(|p| p.parent == "Format" && p.field == field)
        })
    }

    // Both a call and a where clause recognize the same derived
    // dictionary. Only the call may evaluate the manuscript.
    fn manuscript_renderer(&self, site: &Node) -> Option<&Signature> {
        let (role, contract) = self.renderer("render", site)?;
        (!contract.projected_pair && contract.slots.len() == 1 && role.unary.is_none())
            .then_some(role)
    }

    pub fn join_inline(&self, site: &Node) -> Option<(&Arc<Signature>, &Contract)> {
        self.signature("join_inline", site).filter(|(role, c)| {
            c.projected_pair
                && role.name == "JoinInline"
                && role
                    .projection
                    .as_ref()
                    .is_some_and(|p| p.parent == "Format" && p.field == "inline")
        })
    }

    pub fn explicit_index(&self, site: &Node) -> Option<(&Arc<Signature>, &Contract)> {
        self.signature("index", site)
            .filter(|(role, _)| role.name == "Index")
    }

    pub fn index_method(&self, name: &str, site: &Node) -> bool {
        self.index
            && name == "index"
            && !self.has(name, site)
            && self
                .visible_role("Index", site)
                .is_none_or(|role| role.methods.contains_key(name))
    }

    pub fn declare(
        &mut self,
        node: &Node,
        effects: &effects::Catalog,
        types: &declarations::Scope,
    ) -> Check<()> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = identifier(&head)?;
        if self.roles.contains_key(&name) || self.type_roles.contains(&name) {
            return Err(error(&head, Cause::Duplicate(name)));
        }
        let (owner, key) = if let Ok(arg) = one(&head, K::TypeApplyArgument) {
            (parameter(&arg)?, None)
        } else {
            let [owner, key] = children(&head, [K::TypeApplyArgument, K::TypeApplyArgument])?;
            let owner = parameter(&owner)?;
            let key = parameter(&key)?;
            if key == owner {
                return Err(error(&head, Cause::Duplicate(key)));
            }
            (owner, Some(key))
        };
        let result_type = |sig: Node| {
            if let Some(key) = &key {
                let tail = sig
                    .last_child()
                    .filter(|n| n.kind() == K::TypeArrowTail)
                    .ok_or_else(|| unsupported(&sig))?;
                let result = one(&tail, K::TypeExpression)?;
                let wrapper = if sig
                    .first_child()
                    .is_some_and(|n| n.kind() == K::TypeApplyArgument)
                {
                    Some(Rc::new(Command::read(sig, key, &result)?))
                } else {
                    if acts::variable(&sig)? != *key || sig.first_child() != Some(tail) {
                        return Err(unsupported(&sig));
                    }
                    None
                };
                Ok((wrapper, result))
            } else if let Some(tail) = sig.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                Ok((None, one(&tail, K::TypeExpression)?))
            } else {
                Ok((None, sig))
            }
        };
        let mut statements = acts::statements(&block).peekable();
        let has_where = statements
            .peek()
            .is_some_and(|s| s.kind() == K::WhereClause);
        let projection = if let Some(clause) = statements.next_if(|s| {
            s.kind() == K::WhereClause
                && (key.is_some() || s.descendants().any(|n| n.kind() == K::TypeNamedArgument))
        }) {
            Some(self.type_roles.project(clause, &owner, key.as_deref())?)
        } else {
            None
        };
        let parents = if key.is_none() {
            inherited::Parents::read(&owner, &mut statements)?
        } else {
            inherited::Parents::default()
        };
        let (mut outputs, mut members) = roles::declarations(statements)?;
        members.retain(|(pat, _)| result_members::has_receiver(pat));
        if members.is_empty() && key.is_none() && !outputs.is_empty() {
            if has_where {
                return Err(unsupported(&block));
            }
            return self.type_roles.declare(name, outputs);
        }
        if members.is_empty() {
            return Err(unsupported(&head));
        }
        let defaults = if key.is_none() && projection.is_none() {
            defaults::extract(&owner, &mut members)?
        } else {
            Vec::new()
        };
        let is_receiver = |ty: &Node| {
            key.is_none() && projection.is_none() && acts::variable(ty).as_ref() == Ok(&owner)
        };
        let pos = if let Some((pat, _)) = members.first() {
            let annotation = pat
                .children()
                .find(|n| n.kind() == K::PatternTypeAnnotation)
                .ok_or_else(|| unsupported(pat))?;
            let result = result_type(one(&annotation, K::TypeExpression)?)?.1;
            if projection.is_some() || is_receiver(&result) {
                None
            } else {
                let value = identifier(&result)?;
                outputs
                    .iter()
                    .position(|t| identifier(t).is_ok_and(|s| s == value))
            }
        } else {
            None
        };
        if pos.is_none() && key.is_some() && projection.is_none() {
            return Err(unsupported(&head));
        }
        let output = pos.map(|i| outputs.remove(i));
        let rows = outputs
            .iter()
            .map(|decl| {
                if decl.first_child().is_some() {
                    return Err(unsupported(decl));
                }
                identifier(decl)
            })
            .collect::<Check<Vec<_>>>()?;
        let default = output
            .as_ref()
            .filter(|decl| decl.first_child().is_some())
            .map(|decl| primitive(&self.aliases, &one(decl, K::TypeExpression)?))
            .transpose()?;
        let output = output.as_ref().map(identifier).transpose()?;
        let mut methods = HashMap::new();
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
            let (wrapper, result) = result_type(sig.clone())?;
            let pair = key.is_none() && projection.is_some();
            let result = if let (None, Some((_, var))) = (&key, &projection) {
                // 'i -> 'i -> [effects] 'i. Only the last arrow can emit.
                for arg in [&sig, &result] {
                    if acts::variable(arg)? != *var || one(arg, K::TypeArrowTail).is_err() {
                        return Err(unsupported(arg));
                    }
                }
                one(&one(&result, K::TypeArrowTail)?, K::TypeExpression)?
            } else {
                result
            };
            let receiver_result = is_receiver(&result);
            let value = if receiver_result {
                owner.clone()
            } else if let Some((_, variable)) = &projection {
                if wrapper.is_some() || acts::variable(&result)? != *variable {
                    return Err(unsupported(&result));
                }
                variable.clone()
            } else {
                identifier(&result)?
            };
            if body.is_some()
                || owner.strip_prefix('\'') != Some(&identifier(&x)?)
                || output.as_ref().is_some_and(|name| *name != value)
            {
                return Err(unsupported(&pat));
            }
            let method = identifier(&field)?;
            let mut declared = Contract::signature(effects, &sig, &result, &rows)?;
            declared.access = member_access(&pat, &self.bands);
            declared.wrapper = wrapper;
            declared.projected_pair = pair;
            declared.receiver_result = receiver_result;
            if sig != result && is_receiver(&sig) && one(&sig, K::TypeArrowTail).is_ok() {
                declared.receiver_input = true;
            } else if key.is_none() && !pair && sig != result {
                declared.ordinary = Some(Rc::new(effects::MethodArgument::read(
                    types, effects, &sig,
                )?));
            }
            if output.is_none() && projection.is_none() && !receiver_result {
                declared.value = Some(
                    self.aliases
                        .primitive_at(&result, &value)
                        .ok_or_else(|| unsupported(&result))?,
                );
            }
            if methods.insert(method.clone(), declared).is_some() {
                return Err(error(&field, Cause::Duplicate(method)));
            }
            self.methods.entry(method).or_default().push(name.clone());
        }
        for (i, decl) in outputs.iter().enumerate() {
            if !methods.values().any(|c| c.slots.contains(&i)) {
                return Err(unsupported(decl));
            }
        }
        let signature = Arc::new(Signature {
            id: INDEX + 1 + self.roles.len() as u64,
            name: name.clone(),
            output,
            projection: projection.map(|(p, _)| p),
            rows,
            unary: key.is_none().then(UnaryTable::default),
        });
        self.roles.insert(
            name,
            Role {
                access: RoleAccess::at(node, &self.bands),
                parents,
                signature,
                instances: Vec::new(),
                default,
                methods,
                defaults,
            },
        );
        Ok(())
    }

    pub fn layout_by_id(&self, id: usize) -> Option<(&Arc<str>, &Arc<Layout>)> {
        let name = self.layout_names.get(id)?;
        let layout = self.layouts.get(name.as_ref())?;
        (layout.id == id).then_some((name, layout))
    }

    pub fn supports_projection(&self, role: &Signature, owner: &str, site: &Node) -> bool {
        role.projection
            .as_ref()
            .is_none_or(|p| self.type_roles.lookup(p, owner, site).is_ok())
    }

    pub fn method_names(&self, site: &Node) -> impl Iterator<Item = &str> {
        self.methods
            .keys()
            .map(String::as_str)
            .filter(|name| self.has(name, site))
    }

    pub fn has(&self, method: &str, site: &Node) -> bool {
        self.visible(method, site).next().is_some()
    }

    pub fn keyed_receiver(&self, value: &Data) -> bool {
        matches!(value, Data::Record(Some(_), _))
            || (self.scalar_methods.enabled() && value.upper_tag().is_some())
    }

    #[cfg(test)]
    fn select(
        &self,
        owner: &str,
        method: &str,
        key: &Data,
        site: &Node,
    ) -> Check<(&Method, &Dictionary, u64, InputKey)> {
        self.select_with(Keyed::Record(owner), (method, site), key, site, None)
    }

    fn input_key(&self, key: &Data, list: Option<Upper>, site: &Node) -> Check<InputKey> {
        Ok(match key {
            Data::Record(Some(name), _) if let Some(element) = list => InputKey::ListField(
                self.layouts.get(name).ok_or_else(|| unsupported(site))?.id,
                element,
            ),
            Data::Record(Some(name), _) => InputKey::Nominal(
                self.layouts
                    .get(name)
                    .filter(|l| l.arity == 0)
                    .ok_or_else(|| unsupported(site))?
                    .id,
            ),
            _ => InputKey::Fixed(key.upper_tag().ok_or_else(|| unsupported(site))?),
        })
    }

    // `named` spells the member. A delegated call has its own spelling,
    // while an issue is still reported for the whole call at `site`.
    fn select_with(
        &self,
        owner: Keyed<&str>,
        (method, named): (&str, &Node),
        key: &Data,
        site: &Node,
        list: Option<Upper>,
    ) -> Check<(&Method, &Dictionary, u64, InputKey)> {
        let ambiguous = || error(site, Cause::Ambiguous(method.into()));
        let declaration = if self.index_method(method, named) {
            self.visible_role("Index", named)
                .filter(|role| role.signature.id == INDEX)
                .ok_or_else(|| error(site, Cause::Unknown("Index".into())))?
        } else {
            let mut found = self.visible(method, named).map(|(role, _)| role);
            let role = found
                .next()
                .ok_or_else(|| error(site, Cause::Unknown(method.into())))?;
            if found.next().is_some() {
                return Err(ambiguous());
            }
            role
        };
        // The callee receives the entire value. Only the parameter
        // column named by its signature participates in selection.
        let contract = declaration
            .methods
            .get(method)
            .ok_or_else(|| error(site, Cause::Unknown(method.into())))?;
        let key = if let Some(cmd) = &contract.wrapper {
            let Data::Record(Some(actual), _) = key else {
                return Err(mismatch(site));
            };
            if actual != &cmd.name {
                return Err(mismatch(site));
            }
            evidence::Inputs::parameter(self, key, cmd.key).map_err(|_| mismatch(site))?
        } else {
            key
        };
        let input = self.input_key(key, list, site)?;
        let id = declaration.signature.id;
        let selected = match owner {
            Keyed::Record(name) => self
                .layouts
                .get(name)
                .ok_or(Selection::Missing)
                .and_then(|layout| layout.dictionary(id, input)),
            Keyed::Scalar(b) => self.scalar_methods.dictionary(b, id, input),
        }
        .map_err(|e| match e {
            Selection::Ambiguous => ambiguous(),
            _ => error(site, Cause::Unknown(declaration.signature.name.clone())),
        })?;
        selected
            .bodies
            .get(method)
            .map(|m| (m, selected, id, input))
            .ok_or_else(|| error(site, Cause::Unknown(method.into())))
    }
}

// Closed applications retain every argument in declaration order,
// even parameters without a data field. See Command.key_pack.
pub(super) enum StructureArgument {
    Fixed(Node, Upper),
    Sequence(Node),
    Open(Option<String>),
}

pub(super) struct ClosedStructure {
    pub name: String,
    pub layout: Arc<Layout>,
    pub args: Vec<StructureArgument>,
}

impl Driver<'_> {
    pub(super) fn closed_structure_annotation(&self, ty: &Node) -> Option<ClosedStructure> {
        let link = self.link;
        let catalog = &self.attached;
        let owner = link.and_then(|link| link.applied_structure_annotation(ty));
        let mut parts = ty.children().peekable();
        parts.next_if(|n| n.kind() == K::BracketRow);
        if owner.is_some() {
            while parts.next_if(|n| n.kind() == K::TypePathTail).is_some() {}
        }
        if parts.peek()?.kind() != K::TypeApplyArgument {
            return None;
        }
        let name = owner.map(str::to_owned).or_else(|| identifier(ty).ok())?;
        let layout = catalog.layouts.get(&name)?;
        if layout.nested() || layout.fields.is_none() {
            return None;
        }
        let args = parts
            .map(|part| {
                if part.kind() != K::TypeApplyArgument {
                    return None;
                }
                let item = one(&part, K::TypeExpression).ok()?;
                if let Some(key) = product::open_argument(&item) {
                    return Some(StructureArgument::Open(key));
                }
                if let Some(sequence) = self.closed_sequence_argument(&item) {
                    return Some(StructureArgument::Sequence(sequence));
                }
                let bound = match link.and_then(|link| link.structure_annotation(&item)) {
                    Some(owner) if let Some(layout) = catalog.layouts.get(owner) => {
                        if layout.arity != 0 {
                            return None;
                        }
                        Upper::Nominal(layout.id)
                    }
                    // Primitive aliases are collected using their bare
                    // declaration name. Do not reuse a different owner.
                    Some(owner) if identifier(&item).as_deref() != Ok(owner) => return None,
                    _ => match catalog.nominal_key(&item).ok()? {
                        Some(id) => Upper::Nominal(id),
                        None => Upper::Scalar(primitive(&catalog.aliases, &item).ok()?),
                    },
                };
                Some(StructureArgument::Fixed(item, bound))
            })
            .collect::<Option<Vec<_>>>()?;
        let mixed = args.iter().any(|a| matches!(a, StructureArgument::Open(_)));
        if args
            .iter()
            .any(|a| matches!(a, StructureArgument::Sequence(_)))
            && (mixed
                || layout.has_invariant_arguments()
                || kinds::Constructor::at(self, ty)
                    != Some(kinds::Constructor::Structure(layout.id))
                || catalog.aliases.applied_at(ty).is_some()
                || !(0..layout.arity)
                    .all(|i| layout.has_direct_value_parameter(i) && !layout.stores_input(i)))
        {
            return None;
        }
        if mixed
            && (!args
                .iter()
                .any(|a| matches!(a, StructureArgument::Fixed(..)))
                || layout.has_invariant_arguments()
                || !(0..layout.arity)
                    .all(|i| layout.has_direct_value_parameter(i) && !layout.stores_input(i)))
        {
            return None;
        }
        (args.len() == layout.arity).then(|| ClosedStructure {
            name,
            layout: layout.clone(),
            args,
        })
    }

    pub(super) fn closed_sequence_structure(&self, ty: &Node) -> bool {
        self.closed_structure_annotation(ty).is_some_and(|closed| {
            closed
                .args
                .iter()
                .any(|a| matches!(a, StructureArgument::Sequence(_)))
        })
    }

    // A monomorphic alias retains the declaration's original syntax and
    // scope. Do not collapse list and array to the common kinded term.
    fn closed_sequence_argument(&self, ty: &Node) -> Option<Node> {
        let ty = product::transparent_type_group(ty, false).unwrap_or_else(|| ty.clone());
        // Alias expansion can remove a written leading row. Such syntax
        // is not part of this ordinary closed sequence-field path.
        if ty.children().any(|n| n.kind() == K::BracketRow) {
            return None;
        }
        let ty = self.types_at(&ty).aliases.plain_at(&ty).unwrap_or(ty);
        // Walk the written standard constructors, not the erased kind.
        // Every step descends through an argument of the original tree;
        // only the outer monomorphic alias is expanded. The graph and
        // execution paths receive the entire outer annotation, so nested
        // sequence elements remain invariant, including their heads.
        let mut sequence = ty.clone();
        loop {
            if sequence.children().any(|n| n.kind() == K::BracketRow)
                || !kinds::standard_list_head(self, &sequence)
            {
                return None;
            }
            let item = one(
                &self.annotation_list_argument(&sequence).ok()?,
                K::TypeExpression,
            )
            .ok()?;
            let item = product::transparent_type_group(&item, false).unwrap_or(item);
            if let Ok(base) = self.annotation_scalar_element(&sequence) {
                return (kinds::Constructor::at(self, &item)
                    == Some(kinds::Constructor::Scalar(base)))
                .then_some(ty);
            }
            sequence = item;
        }
    }
}

pub(super) struct OpenStructure {
    pub name: String,
    pub layout: Arc<Layout>,
    pub args: Vec<Option<String>>,
}

impl Driver<'_> {
    // §4.2, §4.4. Bare arguments have no conversion of their own.
    // Keep the declaration order even when the fields are permuted.
    pub(super) fn open_structure(&self, ty: &Node) -> Option<OpenStructure> {
        let mut parts = ty.children().peekable();
        let name = identifier(ty).ok()?;
        let name = if let Some(owner) = self
            .link
            .and_then(|link| link.applied_structure_annotation(ty))
        {
            // An applied annotation belongs to the resolved declaration,
            // not to a layout found through the written short name.
            while parts.next_if(|n| n.kind() == K::TypePathTail).is_some() {}
            owner.to_owned()
        } else if let Some(first) = parts.next_if(|n| n.kind() == K::TypePathTail) {
            let (owner, leaf) = linked::member(
                name,
                first,
                std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::TypePathTail)),
            )
            .ok()?;
            let key = format!("{owner}::{}", identifier(&leaf).ok()?);
            if !self.bundled.has_structure(&key) {
                return None;
            }
            key
        } else {
            self.annotated_layout(ty, &name).to_owned()
        };
        if parts.peek()?.kind() != K::TypeApplyArgument {
            return None;
        }
        let layout = self.attached.layouts.get(&name)?;
        let args = parts
            .map(|arg| {
                if arg.kind() != K::TypeApplyArgument {
                    return None;
                }
                let item = one(&arg, K::TypeExpression).ok()?;
                if item.first_child().is_some() {
                    return None;
                }
                if tokens(&item).next()?.text() == "_" && tokens(&item).count() == 1 {
                    Some(None)
                } else {
                    Some(Some(acts::variable(&item).ok()?))
                }
            })
            .collect::<Option<Vec<_>>>()?;
        (layout.arity == args.len()).then(|| OpenStructure {
            name,
            layout: layout.clone(),
            args,
        })
    }
}

// Keep declaration order for field checks and conversions. Several
// bare occurrences of a parameter contribute to the same lower bound.
pub(super) struct Shape {
    unused_formals: std::cell::OnceCell<Vec<bool>>,
    vars: HashMap<String, usize>,
    pub positional: bool,
    pub named_struct: bool,
    tuple_struct: bool,
    pub ordered: Vec<(String, Option<Node>)>,
    pub types: HashMap<String, Node>,
    pub collections: HashMap<Node, (Vec<product::Collection>, usize)>,
    pub applied_enums: HashMap<Node, (usize, Vec<usize>)>,
    pub applied_structs: HashMap<Node, (OpenStructure, Vec<usize>)>,
}

impl Shape {
    fn closed_child(d: &Driver<'_>, ty: &Node) -> bool {
        d.closed_record_owner(ty).is_some() || d.applied_record_term(ty).is_some()
    }

    pub fn constructor_fields<'a>(&'a self, d: &'a Driver<'_>) -> impl Iterator<Item = &'a Node> {
        self.ordered
            .iter()
            .map(|(k, _)| &self.types[k])
            // An alias of a fixed child does not introduce an additional
            // application of a constructor parameter.
            .filter(|ty| {
                kinds::applied(ty)
                    || d.attached.kinds.contains_alias(d, ty)
                        && !Self::closed_child(d, ty)
                        && d.mixed_structure(ty).is_none()
            })
    }

    pub fn variables(&self) -> impl Iterator<Item = (&String, usize)> {
        self.vars.iter().map(|(key, &i)| (key, i))
    }

    // §4.2 defaults an unused formal to Type. Inspect field *types*, not
    // storage columns: a formal under an arrow, row or type constructor
    // is used even when no field stores it directly. Keep this declaration
    // evidence with the syntax shape, not the serialized storage layout.
    pub(super) fn unused_struct_formal(&self, slot: usize) -> bool {
        if !self.named_struct && !self.tuple_struct {
            return false;
        }
        let unused = self.unused_formals.get_or_init(|| {
            let mut unused = vec![true; self.vars.len()];
            for ty in self.types.values() {
                for token in ty.descendants_with_tokens().filter_map(|e| e.into_token()) {
                    if token.kind() == K::SigilIdentifier
                        && let Some(&i) = self.vars.get(token.text())
                    {
                        unused[i] = false;
                    }
                }
            }
            unused
        });
        unused.get(slot) == Some(&true)
    }

    // Positional storage names are internal. Only a tuple struct exposes
    // its fields by index, in declaration order.
    pub(super) fn positional_field(&self, index: usize) -> Option<(&str, &Node)> {
        if !self.tuple_struct {
            return None;
        }
        let (key, _) = self.ordered.get(index)?;
        Some((key, self.types.get(key)?))
    }

    pub(super) fn receiver(&self, name: &str, layout: &Arc<Layout>) -> OpenStructure {
        let mut args = vec![None; layout.arity];
        for (key, &index) in &self.vars {
            args[index] = Some(key.clone());
        }
        OpenStructure {
            name: name.into(),
            layout: layout.clone(),
            args,
        }
    }

    pub fn quantified(&self, ty: &Node) -> bool {
        ty.descendants()
            .any(|node| acts::variable(&node).is_ok_and(|key| self.slot(&key).is_none()))
    }

    pub fn slot(&self, variable: &str) -> Option<usize> {
        self.vars.get(variable).copied()
    }

    pub fn parameter_index(&self, name: &str) -> Check<usize> {
        let ty = &self.types[name];
        let param = acts::variable(ty)?;
        self.vars
            .get(&param)
            .copied()
            .ok_or_else(|| error(ty, Cause::Unknown(param)))
    }

    pub fn read_as(d: &Driver<'_>, declaration: &Node, node: &Node) -> Check<Self> {
        let vars = declaration
            .children()
            .find(|n| n.kind() == K::DeclarationTypeParameterList)
            .map(|n| declarations::parameters(&n))
            .transpose()?
            .unwrap_or_default();
        let mut ordered = Vec::new();
        let mut types = HashMap::new();
        let mut collections = HashMap::new();
        let mut applied_enums = HashMap::new();
        let mut applied_structs = HashMap::new();
        let positional = tokens(node).any(|t| t.kind() == K::LParen)
            || node.kind() == K::EnumVariant
                && node
                    .first_child()
                    .is_some_and(|n| n.kind() == K::TypeExpression);
        for field in node
            .children()
            .filter(|n| matches!(n.kind(), K::StructField | K::TypeExpression))
        {
            let name = if positional {
                format!("item{}", ordered.len())
            } else {
                identifier(&field)?
            };
            let ty = if field.kind() == K::TypeExpression {
                field.clone()
            } else {
                one(&field, K::TypeExpression)?
            };
            // A positional payload can spell the same arrow as
            // C(int, () -> t) or C int (() -> t). Give row inference
            // and field conversion the same arrow node in both cases.
            let ty = product::transparent_type_group(&ty, false)
                .filter(|core| {
                    core.last_child()
                        .is_some_and(|n| n.kind() == K::TypeArrowTail)
                })
                .unwrap_or(ty);
            if types.insert(name.clone(), ty.clone()).is_some() {
                return Err(error(&field, Cause::Duplicate(name)));
            }
            if !vars.is_empty()
                && let Some((path, Some(key))) = d.open_collection(&ty)
                && let Some(&slot) = vars.get(&key)
            {
                collections.insert(ty.clone(), (path, slot));
            } else if !positional
                && node.kind() == K::StructDeclaration
                && !vars.is_empty()
                && ty
                    .first_child()
                    .is_some_and(|t| t.kind() == K::TypeApplyArgument)
                && let Ok(head) = identifier(&ty)
                && let Some(owner) = d.types_at(&ty).owner(&head)
                && let Some(slots) = ty
                    .children()
                    .map(|arg| {
                        if arg.kind() != K::TypeApplyArgument {
                            return None;
                        }
                        vars.get(&parameter(&arg).ok()?).copied()
                    })
                    .collect::<Option<Vec<_>>>()
                && d.types.layout(owner).0 == slots.len()
            {
                applied_enums.insert(ty.clone(), (owner, slots));
            } else if !positional
                && node.kind() == K::StructDeclaration
                && !vars.is_empty()
                && ty.first_child().is_some()
                && let Some(inner) = d.open_structure(&ty)
                && let Some(slots) = inner
                    .args
                    .iter()
                    .map(|n| vars.get(n.as_ref()?).copied())
                    .collect::<Option<Vec<_>>>()
            {
                applied_structs.insert(ty.clone(), (inner, slots));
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
            positional,
            named_struct: !positional && node.kind() == K::StructDeclaration,
            tuple_struct: positional && node.kind() == K::StructDeclaration,
            unused_formals: Default::default(),
            ordered,
            types,
            collections,
            applied_enums,
            applied_structs,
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
    bare_variable(&one(arg, K::TypeExpression)?)
}

// A variable token may also be the head of a type application. A
// projection or a direct premise parameter must consume the whole type.
fn bare_variable(ty: &Node) -> Check<String> {
    if ty.first_child().is_some() {
        return Err(unsupported(ty));
    }
    acts::variable(ty)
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
    if !super::super::aliases::atomic(ty) {
        return Err(unsupported(ty));
    }
    aliases
        .primitive_at(ty, &identifier(ty)?)
        .ok_or_else(|| unsupported(ty))
}
