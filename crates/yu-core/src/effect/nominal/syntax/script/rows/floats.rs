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
        let dispatch =
            graph::representations::Bindings::primitive(self.body, self.operands, Base::Float);
        Some(Scheme::checked_scalar(inputs, output[0], dispatch))
    }
}
