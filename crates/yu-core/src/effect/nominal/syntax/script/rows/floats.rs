//! Restore a checked primitive application. The companion has no free
//! variables, callbacks, local cells, effects or retained callees.
use super::*;
use crate::recursive::branch::primitive::Op;

pub(in super::super) struct FloatMethod {
    pub name: &'static str,
    pub primitive: &'static str,
    pub body: (u32, u32),
    pub operands: &'static [(&'static str, (u32, u32))],
}

impl FloatMethod {
    pub(in super::super) fn scheme(&self) -> Option<Arc<Scheme>> {
        // Check that the actual VM resolver still selects this class of
        // primitives. A new alias or a change of domain forces a cold check.
        let op @ Op::Float(_) = Op::resolve(self.primitive)? else {
            return None;
        };
        let (inputs, output) = op.signature();
        if inputs.len() != self.operands.len()
            || !inputs.iter().all(|&b| b == Base::Float)
            || output != [Base::Float]
        {
            return None;
        }
        let mut ty = Ty::Output(Vec::new(), Bound::scalar(output[0]));
        for (id, &operand) in inputs.iter().enumerate().rev() {
            ty = Ty::Arrow(
                Arc::new(Ty::Input(id, Some(Bound::scalar(operand)))),
                Arc::new(ArrowRows::pure_application()),
                Arc::new(ty),
            );
        }
        Some(Arc::new(Scheme::scalar_function(
            ty,
            Some(graph::representations::Bindings::float_method(self)),
            Box::default(),
        )))
    }
}

#[cfg(test)]
pub(in super::super) fn compare(name: &str, built: Arc<Scheme>, checked: Arc<Scheme>) {
    let mut built = Arc::try_unwrap(built).unwrap();
    let mut checked = Arc::try_unwrap(checked).unwrap();
    let dispatch = built.dispatch.take().unwrap();
    dispatch.check_float_method(&checked.dispatch.take().unwrap());
    // The remaining fields include the complete arrows, diagnostic
    // evidence and obligations. None contain unordered maps here.
    assert_eq!(format!("{built:?}"), format!("{checked:?}"), "{name}");
}
