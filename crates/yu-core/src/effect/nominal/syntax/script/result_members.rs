//! §§6.1–3. Receiver-free declarations participate in companion lookup.
//! Hold on to the declared keys, including any bound leading arguments.
//! Only a solved result can select an implementation.
use super::super::{acts, modules};
use super::*;
use kinds::Term;
use std::collections::HashSet;

#[derive(Default)]
pub(super) struct Catalog {
    roles: HashMap<String, Role>,
    imports: modules::Imports,
    instances: Vec<Instance>,
}

struct Role {
    declaration: Node,
    parameters: Arc<[String]>,
    members: HashMap<String, Member>,
    mixed: bool,
}

#[derive(Clone)]
struct Member {
    access: Access,
    signature: Arc<Signature>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct Signature {
    pub name: String,
    pub parameters: Arc<[String]>,
    pub inputs: Vec<Term>,
    pub result: Term,
    pub effects: attached::Row,
}

#[derive(Clone)]
pub(super) struct Instance {
    pub signature: Arc<Signature>,
    pub key: Vec<Term>,
    pub function: Rc<bindings::Definition>,
    pub site: Node,
    pub value: Data,
}

pub(super) fn has_receiver(pattern: &Node) -> bool {
    pattern.children().any(|n| n.kind() == K::PatternFieldTail)
}

fn child(n: &Node, kind: K) -> Check<Node> {
    n.children()
        .find(|v| v.kind() == kind)
        .ok_or_else(|| unsupported(n))
}

pub(super) fn only_members(role: &Node) -> bool {
    let Some(block) = role.last_child() else {
        return false;
    };
    let mut stmts = acts::statements(&block).peekable();
    stmts.peek().is_some() && stmts.all(|item| binding(&item).is_some())
}

fn name(pattern: &Node) -> Check<String> {
    identifier(&child(pattern, K::IdentifierPattern)?)
}

fn binding(stmt: &Node) -> Option<(Node, Node)> {
    let item = one(stmt, K::BindingStatement).ok()?;
    let header = child(&item, K::BindingHeader).ok()?;
    let pattern = one(&header, K::Pattern).ok()?;
    (!has_receiver(&pattern) && tokens(&header).any(|t| matches!(t.kind(), K::OurKw | K::PubKw)))
        .then_some((item, pattern))
}

impl Catalog {
    pub fn has_owner(&self, name: &str) -> bool {
        self.roles.contains_key(name)
    }
    pub fn is_empty(&self) -> bool {
        self.roles.is_empty()
    }

    pub fn member(
        &self,
        owner: &str,
        name: &str,
        site: &Node,
        bands: &Bands,
    ) -> Option<&Arc<Signature>> {
        let member = self.roles.get(owner)?.members.get(name)?;
        member
            .access
            .reaches(site, bands)
            .then_some(&member.signature)
    }

    pub fn imported(
        &self,
        d: &Driver<'_>,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Check<Option<&Arc<Signature>>> {
        if self.is_empty() {
            return Ok(None);
        }
        let key = match d.link {
            Some(link) if !link.flat => link.result_member(position, name, site)?,
            _ => self.imports.lookup(name, site)?,
        };
        Ok(key
            .and_then(|k| k.rsplit_once("::"))
            .and_then(|(owner, short)| self.member(owner, short, site, &d.attached.bands)))
    }

    pub fn value(&self, i: usize) -> &Data {
        &self.instances[i].value
    }

    pub fn instances(&self) -> impl Iterator<Item = Instance> + '_ {
        self.instances.iter().cloned()
    }

    pub fn select(
        &self,
        d: &Driver<'_>,
        member: &Signature,
        site: &Node,
        vars: &HashMap<String, Term>,
    ) -> Check<Option<usize>> {
        let Some(key) = member
            .parameters
            .iter()
            .map(|p| vars.get(p).filter(|t| t.concrete()))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        let mut candidates = self.instances.iter().enumerate().filter(|(_, instance)| {
            if instance.signature.name != member.name {
                return false;
            }
            let mut matching = HashMap::new();
            instance
                .key
                .iter()
                .zip(&key)
                .all(|(t, a)| t.constrain(a, &mut matching))
        });
        let Some((chosen, first)) = candidates.next() else {
            return Err(error(
                site,
                Cause::MissingImpl {
                    method: member.name.clone(),
                    receiver: key.iter().map(|k| k.text(d)).collect::<Vec<_>>().join(" "),
                },
            ));
        };
        if let Some((_, second)) = candidates.next() {
            let candidates = [first, second]
                .into_iter()
                .chain(candidates.map(|(_, entry)| entry))
                .map(|entry| {
                    (
                        entry
                            .key
                            .iter()
                            .map(|t| t.text(d))
                            .collect::<Vec<_>>()
                            .join(" "),
                        entry.site.text_range().into(),
                    )
                })
                .collect();
            return Err(error(
                site,
                Cause::AmbiguousImpl {
                    method: member.name.clone(),
                    candidates,
                },
            ));
        }
        Ok(Some(chosen))
    }
}

impl Driver<'_> {
    // Record importable names before building the lexical file scope.
    // Elaborate the signatures once named data and effects are available.
    pub(super) fn result_imports(
        &mut self,
        roles: &[Node],
        statements: &mut Vec<Node>,
    ) -> Check<()> {
        if self.link.is_some()
            || roles.is_empty()
            || !statements.iter().any(|s| s.kind() == K::UseDeclaration)
        {
            return Ok(());
        }
        let keys = member_keys(roles, &self.attached.bands)?;
        if keys.is_empty() {
            return Ok(());
        }
        for item in std::mem::take(statements) {
            if item.kind() == K::UseDeclaration
                && self.attached.results.imports.companion(
                    self.lib,
                    &item,
                    &keys,
                    &self.attached.bands,
                )?
            {
                continue;
            }
            statements.push(item);
        }
        Ok(())
    }

    pub(super) fn declare_results(&mut self, role: &Node) -> Check<bool> {
        let Some(block) = role.last_child() else {
            return Ok(false);
        };
        let mut mixed = false;
        let mut members = Vec::new();
        for stmt in acts::statements(&block) {
            if let Some(pair) = binding(&stmt) {
                members.push(pair);
            } else {
                mixed = true;
            }
        }
        if members.is_empty() {
            return Ok(false);
        }
        let head = child(role, K::TypeExpression)?;
        let owner = identifier(&head)?;
        let mut seen = HashSet::new();
        let parameters: Arc<[_]> = kinds::arguments(&head)
            .map(|a| {
                let v = acts::variable(&a)?;
                if !seen.insert(v.clone()) {
                    return Err(error(&a, Cause::Duplicate(v)));
                }
                Ok(v)
            })
            .collect::<Check<Vec<_>>>()?
            .into();
        if parameters.is_empty() {
            return Err(error(&head, Cause::Arity));
        }
        let mut signatures = HashMap::new();
        for (item, pat) in members {
            let label = name(&pat)?;
            let access = Access::declared(&child(&item, K::BindingHeader)?, &self.attached.bands);
            if item.children().any(|n| n.kind() == K::BindingBody) {
                return Err(unsupported(&item));
            }
            let annotation = child(&pat, K::PatternTypeAnnotation)?;
            let mut ty = one(&annotation, K::TypeExpression)?;
            let mut inputs = Vec::new();
            while let Some(tail) = ty.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                if let Some(row) = ty.children().find(|n| n.kind() == K::BracketRow) {
                    return Err(unsupported(&row));
                }
                inputs.push(Term::read(self, &ty)?);
                ty = one(&tail, K::TypeExpression)?;
            }
            if inputs.is_empty() {
                return Err(error(&ty, Cause::ValueMember(label)));
            }
            let result = Term::read(self, &ty)?;
            if parameters.iter().any(|v| !result.mentions(v)) {
                return Err(mismatch(&ty));
            }
            let effects = if let Some(row) = ty.children().find(|n| n.kind() == K::BracketRow) {
                attached::Contract::fixed_row(&self.effects.catalog, &row)?
            } else {
                Vec::new()
            };
            let signature = Arc::new(Signature {
                name: format!("{owner}::{label}"),
                parameters: parameters.clone(),
                inputs,
                result,
                effects: attached::Row::Fixed(effects.into()),
            });
            let member = Member { access, signature };
            if signatures.insert(label.clone(), member).is_some() {
                return Err(error(&pat, Cause::Duplicate(label)));
            }
        }
        let entry = Role {
            declaration: role.clone(),
            parameters,
            members: signatures,
            mixed,
        };
        if self
            .attached
            .results
            .roles
            .insert(owner.clone(), entry)
            .is_some()
        {
            return Err(error(&head, Cause::Duplicate(owner)));
        }
        Ok(!mixed)
    }

    pub(super) fn implement_results(&mut self, item: &Node) -> Check<bool> {
        if self.attached.results.is_empty() {
            return Ok(false);
        }
        let Some(head) = item.first_child().filter(|n| n.kind() == K::TypeExpression) else {
            return Ok(false);
        };
        let Ok(owner) = identifier(&head) else {
            return Ok(false);
        };
        let Some(role) = self.attached.results.roles.get(&owner) else {
            return Ok(false);
        };
        let signature_only = !role.mixed;
        let block = item.last_child().ok_or_else(|| unsupported(item))?;
        if item.children().count() != 2
            || !matches!(
                block.kind(),
                K::IndentedStatementBlock | K::BracedStatementBlockExpression
            )
        {
            return Err(unsupported(item));
        }
        let key = kinds::arguments(&head)
            .map(|ty| Term::read(self, &ty))
            .collect::<Check<Vec<_>>>()?;
        if role.parameters.len() != key.len() {
            return Err(error(&head, Cause::Arity));
        }
        kinds::implementation(self, &role.declaration, &head)?;
        let mut pending = role.members.clone();
        for stmt in acts::statements(&block) {
            let Some((node, pat)) = binding(&stmt) else {
                if signature_only {
                    return Err(unsupported(&stmt));
                }
                continue;
            };
            let label = name(&pat)?;
            let signature = pending
                .remove(&label)
                .filter(|m| m.access.reaches(item, &self.attached.bands))
                .ok_or_else(|| error(&pat, Cause::Unknown(label.clone())))?
                .signature;
            if !modules::function(&node) {
                return Err(error(&pat, Cause::Arity));
            }
            let (_, value) = self.binding(&mut Env::default(), &node, None)?;
            let Data::Function(function) = &value else {
                return Err(unsupported(&node));
            };
            if signature.inputs.len() != function.params.len() {
                return Err(error(&pat, Cause::Arity));
            }
            self.attached.results.instances.push(Instance {
                signature,
                key: key.clone(),
                function: function.clone(),
                site: head.clone(),
                value,
            });
        }
        if let Some(missing) = pending.keys().min() {
            return Err(error(&head, Cause::Unknown(missing.clone())));
        }
        Ok(signature_only)
    }
}

// The first component of a path is a reference in the current body.
// Following a lexical function transfers only its own sub-tree.
#[derive(Clone, Default)]
pub(super) struct Choices {
    pub selected: Option<Rc<Data>>,
    pub next: rustc_hash::FxHashMap<u32, Rc<Choices>>,
}

impl Choices {
    pub fn insert(&mut self, path: &[u32], choice: Data) {
        let mut at = self;
        for &key in path {
            at = Rc::make_mut(at.next.entry(key).or_default());
        }
        at.selected = Some(Rc::new(choice));
    }
    pub fn at(&self, site: &Node) -> Option<&Rc<Self>> {
        self.next.get(&u32::from(site.text_range().start()))
    }
}

impl Driver<'_> {
    pub(super) fn result_choices<'a>(
        &'a self,
        env: &'a Env,
        site: &Node,
    ) -> Option<&'a Rc<Choices>> {
        env.result_choices
            .as_deref()
            .and_then(|c| c.at(site))
            .or_else(|| self.decisions.result_members.get(site))
    }
    pub(super) fn result_implementation<'a>(
        &'a self,
        env: &'a Env,
        site: &Node,
    ) -> Option<&'a Data> {
        self.result_choices(env, site)?.selected.as_deref()
    }
}

impl Data {
    pub(super) fn attach_results(&mut self, choices: &Rc<Choices>) {
        let callee = self.owned_callee();
        let env = match callee {
            Self::OpenMember(prefix) => {
                if let Some(f) = choices
                    .next
                    .get(&prefix.site)
                    .and_then(|v| v.selected.as_ref())
                    && let Some(concrete) = prefix.bind(f)
                {
                    *callee = concrete;
                }
                return;
            }
            Self::Partial(p) => &mut Rc::make_mut(p).local,
            Self::Lambda(env, ..) => Rc::make_mut(env),
            _ => return,
        };
        env.result_choices = Some(choices.clone());
    }
}

/// The members of each role that has some without a receiver.
pub(in super::super) type Keys = HashMap<String, HashMap<String, (String, Access)>>;

pub(in super::super) fn member_keys(roles: &[Node], bands: &Bands) -> Check<Keys> {
    let mut keys = HashMap::new();
    for role in roles.iter().filter(|n| n.kind() == K::RoleDeclaration) {
        let Some(block) = role.last_child() else {
            continue;
        };
        for (item, pat) in acts::statements(&block).filter_map(|s| binding(&s)) {
            let owner = identifier(&child(role, K::TypeExpression)?)?;
            let member = name(&pat)?;
            keys.entry(owner.clone())
                .or_insert_with(HashMap::new)
                .insert(
                    member.clone(),
                    (
                        format!("{owner}::{member}"),
                        Access::declared(&child(&item, K::BindingHeader)?, bands),
                    ),
                );
        }
    }
    Ok(keys)
}
