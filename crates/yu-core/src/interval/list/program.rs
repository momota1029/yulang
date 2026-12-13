//! Monomorphic lists for the resolved ground fragment of Fresh.Weak.
//! The linker supplies already selected conversions, including composed
//! ones. Its bodies must return the representation of the declared target.
use super::{Builder, Error, Parameter};
use crate::fatal::Exit;
use num_bigint::BigInt;
use std::{collections::HashMap, ops::Range, sync::Arc};

#[derive(Debug)]
pub struct Image {
    code: Vec<Plan>,
    result: usize,
    generalized: bool,
}

impl Image {
    pub fn code(&self) -> &[Plan] {
        &self.code
    }
    pub fn result(&self) -> usize {
        self.result
    }
    /// A returned polymorphic [] has no chosen element type.
    pub fn generalized(&self) -> bool {
        self.generalized
    }

    /// All declarations run in construction order, including those after
    /// the selected result. Only that result needs a backing vector.
    pub fn run(&self) -> Exit<Vec<Atom>> {
        let mut out = Vec::with_capacity(self.code[self.result].items.len());
        for (i, plan) in self.code.iter().enumerate() {
            for item in &plan.items {
                let kept = i == self.result;
                if let Some(cast) = item.cast {
                    match cast((*item.value).clone()) {
                        Exit::Abort(msg) => return Exit::Abort(msg),
                        Exit::Return(v) if kept => out.push(v),
                        Exit::Return(_) => {}
                    }
                } else if kept {
                    out.push((*item.value).clone());
                }
            }
        }
        Exit::Return(out)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Atom {
    Num(BigInt),
    Bit(bool),
    Rat(crate::interval::Rational),
    Float(f64),
    Text(Arc<str>),
}

impl Atom {
    pub(crate) fn source(&self) -> &'static str {
        match self {
            Self::Num(_) => "int",
            Self::Bit(_) => "bool",
            Self::Rat(_) => "rat",
            Self::Float(_) => "float",
            Self::Text(_) => "str",
        }
    }
}

pub type Conversion = fn(Atom) -> Exit<Atom>;

/// A table of resolved ground paths keyed by (target, source).
/// Multiple candidate paths must already have been resolved by the caller.
pub struct Library {
    types: HashMap<String, HashMap<String, Conversion>>,
}

fn canonical(ty: &str) -> &str {
    if ty == "frac" { "rat" } else { ty }
}

impl Default for Library {
    fn default() -> Self {
        use crate::interval::Rational;
        let mut lib = Self {
            types: HashMap::new(),
        };
        lib.link("int", "rat", |v| {
            let Atom::Num(n) = v else { unreachable!() };
            Exit::Return(Atom::Rat(Rational::from_integer(n)))
        });
        lib.link("int", "float", |v| {
            let Atom::Num(n) = v else { unreachable!() };
            Exit::Return(Atom::Float(Rational::from_integer(n).to_f64()))
        });
        lib.link("rat", "float", |v| {
            let Atom::Rat(q) = v else { unreachable!() };
            Exit::Return(Atom::Float(q.to_f64()))
        });
        lib
    }
}

impl Library {
    pub fn declare(&mut self, ty: &str) {
        self.types.entry(canonical(ty).to_owned()).or_default();
    }

    /// Returns false on a duplicate or an attempt to override identity.
    pub fn link(&mut self, from: &str, to: &str, cast: Conversion) -> bool {
        let (from, to) = (canonical(from), canonical(to));
        if from == to {
            return false;
        }
        self.declare(from);
        let paths = self.types.entry(to.to_owned()).or_default();
        if paths.contains_key(from) {
            return false;
        }
        paths.insert(from.to_owned(), cast);
        true
    }

    pub(crate) fn known(&self, name: &str) -> bool {
        crate::interval::Base::from_name(name).is_some() || self.types.contains_key(name)
    }
}

#[derive(Debug)]
pub struct Plan {
    pub site: Range<usize>,
    pub parameter: Argument,
    pub items: Vec<Instruction>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Argument {
    Expected(String),
    Union(Vec<String>),
}

#[derive(Debug)]
pub struct Instruction {
    pub site: Range<usize>,
    pub value: Arc<Atom>,
    cast: Option<Conversion>,
}

impl Instruction {
    pub fn converts(&self) -> bool {
        self.cast.is_some()
    }
}

/// A single literal or generalized function body. None denotes its input.
pub(crate) struct Template {
    pub builder: Builder<String>,
    pub values: Vec<Option<Arc<Atom>>>,
}

pub(crate) struct Job {
    pub site: Range<usize>,
    pub template: Arc<Template>,
    pub input: Option<Arc<Atom>>,
    pub target: Option<String>,
}

pub(crate) fn assemble(
    jobs: Vec<Job>,
    result: usize,
    generalized: bool,
    lib: &Library,
) -> Result<Image, Range<usize>> {
    let mut code = Vec::with_capacity(jobs.len());
    for (i, job) in jobs.into_iter().enumerate() {
        let arg = job.input.as_ref().map(|v| v.source().to_owned());
        let template = &job.template;
        let mut binding = template.builder.bind(i, arg.as_slice());
        let mut paths = Vec::new();
        if let Some(target) = job.target {
            binding
                .require(target, |_, from, to| {
                    let path = if from == to {
                        None
                    } else {
                        Some(*lib.types.get(to).and_then(|m| m.get(from)).ok_or(())?)
                    };
                    paths.push(path);
                    Ok::<(), ()>(())
                })
                .map_err(|e| match e {
                    Error::Boundary { site, .. } => site,
                    Error::Conflict => unreachable!("one collected target per job"),
                })?;
        }
        let plan = binding.finish();
        let parameter = match plan.parameter {
            Parameter::Expected(t) => Argument::Expected(t),
            Parameter::Union(ts) => Argument::Union(ts.into_iter().cloned().collect()),
        };
        let items = plan
            .elements
            .iter()
            .zip(&template.values)
            .enumerate()
            .map(|(index, (element, v))| {
                let value = v
                    .as_ref()
                    .or(job.input.as_ref())
                    .expect("input of a resolved unary call");
                Instruction {
                    site: element.site.clone(),
                    value: value.clone(),
                    cast: paths.get(index).copied().flatten(),
                }
            })
            .collect();
        code.push(Plan {
            site: job.site,
            parameter,
            items,
        });
    }
    Ok(Image {
        code,
        result,
        generalized,
    })
}
