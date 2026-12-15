//! Bundled standard modules use the same specialization, call conventions
//! and projection rules as script definitions. Keep their qualified keys
//! separate from local names and load each module only on demand.
use super::super::prelude::Module;
use super::*;
use crate::recursive::branch::primitive::{Call, Op as Primitive};

#[derive(Default)]
pub(super) struct Modules {
    pub imports: super::super::modules::Imports,
    loaded: HashMap<&'static str, Node>,
    console: Option<ConsoleScope>,
    exports: HashMap<&'static str, HashMap<String, Data>>,
    private: HashMap<String, Node>,
}

struct ConsoleScope {
    sources: [Node; 2],
}

impl Modules {
    pub(super) fn publish(&mut self, path: &'static str, name: String, value: Data) {
        self.exports.entry(path).or_default().insert(name, value);
    }

    pub(super) fn imported(&self, key: &str) -> Option<&Data> {
        let (path, name) = key.rsplit_once("::")?;
        self.qualified(path, name)
    }

    pub(super) fn qualified(&self, path: &str, name: &str) -> Option<&Data> {
        let owner = Module::values(path).map_or(path, |(key, _)| key);
        self.exports.get(owner)?.get(name)
    }

    pub(super) fn import_console(&mut self, console: Node, fmt: Node, globals: &Env) {
        self.exports.insert(CONSOLE, globals.names.clone());
        self.console = Some(ConsoleScope {
            sources: [console, fmt],
        });
    }

    pub(super) fn in_console(&self, site: &Node) -> bool {
        self.console.as_ref().is_some_and(|c| {
            site.ancestors()
                .last()
                .is_some_and(|root| c.sources.contains(&root))
        })
    }

    pub(super) fn console_value(&self, name: &str, site: &Node) -> Option<&Data> {
        let value = self.qualified(CONSOLE, name)?;
        self.in_console(site).then_some(value)
    }

    pub fn visible(&self, owner: &str, site: &Node) -> bool {
        self.private
            .get(owner)
            .is_none_or(|root| site.ancestors().last().as_ref() == Some(root))
    }

    pub fn annotation<'a>(&'a self, name: &'a str, ty: &Node) -> &'a str {
        self.private
            .keys()
            .find(|key| key.rsplit("::").next() == Some(name) && self.visible(key, ty))
            .map_or(name, String::as_str)
    }
}

pub(super) const CONSOLE: &str = "std::io::console";
pub(super) const STRINGS: &str = "std::text::str";
pub(super) const LIST: &str = "std::data::list";
pub(super) const RESULT: &str = "std::data::result";
const CONFIG: &str = "std::text::config";

// Infer the actual Yulang wrappers in the defining environment. Only
// schemes cross images. A missing scheme still reserves its method
// name on a known receiver, so that it cannot become a record constraint.
pub(in super::super) type Interfaces = HashMap<&'static str, Interface>;

pub(in super::super) struct Interface {
    pub(super) functions: HashMap<String, Arc<Scheme>>,
    pub(super) methods: HashMap<String, Option<Arc<Scheme>>>,
}

impl Prelude {
    pub(super) fn prepare_interfaces(&self) -> Check<()> {
        let cache = self.interfaces();
        if !self.standard_entry || cache.get().is_some() {
            return Ok(());
        }
        let mut interfaces = Interfaces::new();
        for (path, owner) in [
            (STRINGS, "str"),
            (LIST, "list"),
            (RESULT, "result"),
            ("std::int", "int"),
            ("std::data::range", "range"),
        ] {
            interfaces.insert(path, self.infer_interface(path, owner)?);
        }
        cache.get_or_init(|| interfaces);
        Ok(())
    }

    fn infer_interface(&self, path: &'static str, owner: &str) -> Check<Interface> {
        let mut source = self.driver()?;
        source.load_library(path)?;
        let mut group = source.bundled.exports[path]
            .values()
            .filter_map(Data::row_definition)
            .chain(
                source
                    .methods
                    .iter()
                    .filter(|((ty, _), _)| ty == owner)
                    .map(|(_, f)| f),
            )
            .cloned()
            .collect::<Vec<_>>();
        group.sort_by_key(|f| f.body.text_range().start());
        source.infer_rows(&mut group)?;
        let functions = source.bundled.exports[path]
            .iter()
            .filter_map(|(name, v)| {
                Some((name.clone(), v.row_definition()?.inferred.get()?.clone()))
            })
            .collect();
        let methods = source
            .methods
            .into_iter()
            .filter(|((ty, _), _)| ty == owner)
            .map(|((_, name), f)| (name, f.inferred.get().cloned()))
            .collect();
        Ok(Interface { functions, methods })
    }
}

impl Driver<'_> {
    // Imported bodies retain their defining type environment. In
    // particular a caller's enum glob cannot capture a library pattern.
    pub(super) fn types_at(&self, site: &Node) -> &super::super::declarations::Scope {
        if !self.bundled.loaded.is_empty()
            && let Some(root) = site.ancestors().last()
            && self.bundled.loaded.values().any(|n| *n == root)
        {
            &self.lib.exports
        } else {
            &self.types
        }
    }

    pub(super) fn load_library(&mut self, path: &str) -> Check<()> {
        if let Some((key, module)) = Module::values(path) {
            match module {
                Module::Console => (),
                Module::Nondet if self.bundled.exports.contains_key(key) => (),
                Module::Nondet => self.load_nondet()?,
                _ => self.load_module(key, module)?,
            }
        }
        Ok(())
    }

    fn load_module(&mut self, path: &'static str, module: Module) -> Check<()> {
        if self.bundled.loaded.contains_key(path) {
            return Ok(());
        }
        let root = self.lib.bundled(module)?;
        self.bundled.loaded.insert(path, root.clone());
        for item in root.children() {
            match item.kind() {
                K::BindingStatement if exports::public(&item) => {
                    let (name, value) = self.binding(&mut Env::default(), &item, None)?;
                    if let Some(ty) = self
                        .lib
                        .interfaces()
                        .get()
                        .and_then(|all| all.get(path))
                        .and_then(|ts| ts.functions.get(&name))
                        && let Some(f) = value.row_definition()
                    {
                        let _ = f.inferred.set(ty.clone());
                    }
                    self.bundled.publish(path, name, value);
                }
                K::TypeDeclaration => {
                    let mut ty = identifier(&item)?;
                    let mut children = item.children().peekable();
                    if let Some(params) =
                        children.next_if(|x| x.kind() == K::DeclarationTypeParameterList)
                    {
                        super::super::declarations::parameters(&params)?;
                    }
                    let companion = children
                        .next()
                        .filter(|x| {
                            x.kind() == K::DeclarationCompanion && children.next().is_none()
                        })
                        .ok_or_else(|| unsupported(&item))?;
                    let block = single(&companion)?;
                    let mut members = block
                        .children()
                        .filter(|n| n.kind() == K::Statement)
                        .peekable();
                    if let Some(first) = members.next_if(|stmt| {
                        stmt.first_child()
                            .is_some_and(|n| n.kind() == K::StructDeclaration)
                    }) {
                        let inner = one(&first, K::StructDeclaration)?;
                        if identifier(&inner)? != "self" {
                            return Err(unsupported(&inner));
                        }
                        ty = format!("{path}::{ty}");
                        self.structure(&inner, ty.clone())?;
                        self.bundled.private.insert(ty.clone(), root.clone());
                    }
                    for stmt in members {
                        self.method(&one(&stmt, K::BindingStatement)?, &ty)?;
                    }
                }
                K::StructDeclaration => {
                    self.structure(&item, format!("{path}::{}", identifier(&item)?))?
                }
                _ => return Err(unsupported(&item)),
            }
        }
        Ok(())
    }

    pub(super) fn text_path(
        &mut self,
        env: &mut Env,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let [text, module, item, args @ ..] = *rest else {
            return Err(unsupported(site));
        };
        if [text, module, item].iter().any(|x| x.kind() != K::PathTail)
            || identifier(text)? != "text"
        {
            return Err(unsupported(site));
        }
        let (path, source) = match identifier(module)?.as_str() {
            "str" => (STRINGS, Module::Strings),
            "config" => (CONFIG, Module::Config),
            _ => return Err(error(module, Cause::Unknown(identifier(module)?))),
        };
        self.load_module(path, source)?;
        let name = identifier(item)?;
        let key = format!("{path}::{name}");
        *rest = args;
        if self.shapes.contains_key(&key) && self.bundled.visible(&key, site) {
            let arg = self.argument(env, rest, site)?;
            self.construct(key, arg, site)
        } else {
            self.bundled
                .qualified(path, &name)
                .cloned()
                .ok_or_else(|| error(item, Cause::Unknown(name)))
        }
    }

    pub(super) fn companion<'a>(&mut self, value: &'a Data) -> Check<Option<&'a str>> {
        if self.lib.standard_entry {
            if matches!(value, Data::Sequence(_) | Data::Columns(_)) {
                self.load_library(LIST)?;
                return Ok(Some("list"));
            }
            if !matches!(value, Data::Symbol(_, None)) && self.matches_type(value, "result") {
                self.load_library(RESULT)?;
                return Ok(Some("result"));
            }
        }
        Ok(value.nominal())
    }

    pub(super) fn string_method(
        &mut self,
        value: &Data,
        key: &str,
    ) -> Check<Option<Rc<bindings::Definition>>> {
        if !matches!(
            value,
            Data::Scalar(Base::Str, _) | Data::Inferred(..) | Data::Pending(_)
        ) {
            return Ok(None);
        }
        self.load_module(STRINGS, Module::Strings)?;
        Ok(self.methods.get(&("str".into(), key.into())).cloned())
    }

    pub(super) fn primitive_builtin(
        &mut self,
        env: &mut Env,
        op: Primitive,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let mut args = [0; 3];
        for (&ty, slot) in op.signature().0.iter().zip(&mut args) {
            let value = self.argument(env, rest, site)?;
            let expr = self.scalar_input(value, site).require(ty, site)?;
            *slot = self.slot(expr);
        }
        Ok(self.primitive_call(op, args))
    }

    fn primitive_call(&mut self, op: Primitive, args: [usize; 3]) -> Data {
        let result = self.cells.len();
        self.steps
            .push(Step::Primitive(Box::new(Call { op, args, result })));
        if op == Primitive::Split {
            let i = self.list_slot(product::text(""));
            self.list_writers.insert(i, lists::Writer::Fixed(Base::Str));
            return Data::Sequence(i);
        }
        let mut allocate = |&ty: &Base| {
            let slot = self.transfer_cell(match ty {
                Base::Str => product::text(""),
                Base::Bool => Expr::Literal(Value::Bit(false)),
                Base::Int => Expr::Literal(Value::Num(0.into())),
                _ => unreachable!(),
            });
            Data::Scalar(ty, Expr::Read(slot + 1))
        };
        match op.signature().1 {
            [one] => allocate(one),
            fields => Data::Tuple(fields.iter().map(allocate).collect()),
        }
    }
}
