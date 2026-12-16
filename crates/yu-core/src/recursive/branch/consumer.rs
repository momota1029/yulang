//! Post-SCC specialization for a named enum argument.
//! See Fresh.Interval.UnionFlow.Returns.Consumer.Definition.end_to_end.
//! Each arm contributes interval projections, including shadowed arms.
//! Runtime dispatch uses only the first target for each tag.
use super::{
    Base, Error, Executable, Image, Nominal, Outcome, Program, Signature, Union, Value,
    cases::{Layout, Plan},
    infer::Profile,
    shape::Shape,
};
use crate::{effect::nominal::Key, fatal::Exit};
use std::sync::Arc;

/// Compiled once and shared by calls at unrelated type arguments.
#[derive(Debug)]
pub struct Consumer {
    layout: Arc<Layout>,
    first: Vec<usize>,
    result: Shape,
    cells: Vec<Cell>,
    code: Executable,
}

/// The input masks and the executable are borrowed. The only variable
/// sized result is the list of columns of a nominal return type.
#[derive(Debug)]
pub struct Instance<'a> {
    consumer: &'a Consumer,
    inputs: &'a [Union],
    scalar: Union,
    nominal: Option<Nominal>,
}

#[derive(Debug)]
struct Cell {
    port: usize,
    dest: Option<usize>,
    rule: Signature,
}

impl Consumer {
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn image(&self) -> &Image {
        &self.code.0
    }

    pub fn projections(&self) -> usize {
        self.cells.len()
    }

    /// Supply one union per declared parameter. Use NEVER for an
    /// empty union, which still admits constant lower contributions.
    pub fn bind<'a>(&'a self, inputs: &'a [Union]) -> Option<Instance<'a>> {
        if inputs.len() != self.layout.parameters.len() {
            return None;
        }
        let mut scalar = Union::NEVER;
        let mut nominal = match self.result {
            Shape::Named { owner, width } => Some(Nominal {
                owner,
                columns: vec![Union::NEVER; width],
            }),
            Shape::Scalar | Shape::Bottom => None,
        };
        let columns = match &mut nominal {
            Some(n) => n.columns.as_mut_slice(),
            None => std::slice::from_mut(&mut scalar),
        };
        for cell in &self.cells {
            let input = if cell.port == 0 {
                Union::atom(Base::Bool)
            } else {
                inputs[cell.port - 1]
            };
            let value = cell.rule.apply(input)?;
            if let Some(index) = cell.dest {
                columns[index] = columns[index].join(value);
            } else if value != Union::NEVER {
                return None;
            }
        }
        Some(Instance {
            consumer: self,
            inputs,
            scalar,
            nominal,
        })
    }
}

impl Instance<'_> {
    pub fn scalar(&self) -> Option<Union> {
        self.nominal.is_none().then_some(self.scalar)
    }

    pub fn nominal(&self) -> Option<&Nominal> {
        self.nominal.as_ref()
    }

    pub fn result_type(&self) -> String {
        self.consumer
            .image()
            .format_result(self.scalar, self.nominal())
            .expect("inferred output has a registered layout")
    }

    /// Reject a mismatched key or payload before entering the body.
    /// Dispatch consumes no call frame. A nullary arm gets the private bit.
    pub fn run(&self, key: Key, payload: Option<Value>, depth: usize) -> Option<Exit<Outcome>> {
        let layout = &self.consumer.layout;
        if key.owner != layout.owner {
            return None;
        }
        let (_, port) = layout.variants.get(key.tag)?;
        let value = match (*port, payload) {
            (0, None) => Value::Bit(false),
            (0, Some(_)) | (_, None) => return None,
            (j, Some(v)) if self.inputs[j - 1].contains(v.kind()) => v,
            _ => return None,
        };
        self.consumer
            .code
            .run(self.consumer.first[key.tag], value, depth)
    }
}

impl Program {
    /// Export a resolved case function. All target bodies and interval
    /// signatures have already been inferred in their own components.
    pub fn into_consumer(self, layout: Arc<Layout>, plan: &Plan) -> Result<Consumer, Error> {
        if layout.owner != plan.owner()
            || layout.parameters.len() != plan.arity
            || !layout.valid()
            || layout.variants.len() != plan.first.len()
            || layout
                .variants
                .iter()
                .zip(&plan.first)
                .any(|((_, j), arm)| *j != arm.port)
            || self
                .image()
                .layout(layout.owner)
                .is_some_and(|other| other != layout.as_ref())
        {
            return Err(Error::Inconsistent);
        }
        let mut result = Shape::Bottom;
        let mut cells = Vec::with_capacity(plan.rows.len());
        for arm in &plan.rows {
            let profile = self
                .signatures
                .get(arm.target)
                .ok_or(Error::MissingTarget(arm.target))?;
            let shape = match profile {
                Profile::Bottom(_) => Shape::Bottom,
                Profile::Scalar(_) => Shape::Scalar,
                Profile::Named(owner, columns) => Shape::Named {
                    owner: *owner,
                    width: columns.len(),
                },
            };
            result = result.join(shape)?;
            for (i, &rule) in profile.columns().iter().enumerate() {
                cells.push(Cell {
                    port: arm.port,
                    dest: (shape != Shape::Bottom).then_some(i),
                    rule,
                });
            }
        }
        Ok(Consumer {
            layout,
            first: plan.first.iter().map(|a| a.target).collect(),
            result,
            cells,
            code: self.into_absolute(),
        })
    }
}
