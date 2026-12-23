//! Bind the bundled act only when every operation has the expected
//! nominal path, argument fields and reply type.
use super::*;

impl Catalog {
    pub(super) fn hdf5(
        &mut self,
        parent: u64,
        types: &declarations::Scope,
        node: &Node,
    ) -> Check<()> {
        use Hdf5Op::*;
        let ops = &self.by_parent[&parent];
        let int = Ty::Scalar(Base::Int);
        let ints = Ty::List(Base::Int);
        let values = Ty::List(Base::Float);
        let names = Ty::List(Base::Str);
        let text = Ty::Scalar(Base::Str);
        let flag = Ty::Scalar(Base::Bool);
        let path = Ty::Path(types.path_layout.ok_or_else(|| unsupported(node))?);
        let read = *ops.get("read").ok_or_else(|| unsupported(node))?;
        if !self
            .replies
            .get(&read)
            .is_some_and(|p| p.flat_tuple(&[values, ints, ints]))
        {
            return Err(unsupported(node));
        }
        let declarations = [
            ("open", Open, &[path, text, flag][..], int),
            ("create", Create, &[path, text, flag, names, names], int),
            ("rows", Rows, &[int], int),
            ("cols", Cols, &[int], int),
            ("row_ids", RowIds, &[int, int, int], names),
            ("col_ids", ColIds, &[int, int, int], names),
            (
                "read",
                Read,
                &[int, int, int, int, int],
                Ty::ProductReply(read),
            ),
            (
                "write",
                Write,
                &[int, int, int, int, int, values, ints, ints],
                Ty::Unit,
            ),
            ("save", Save, &[int], Ty::Unit),
            ("close", Close, &[int], Ty::Unit),
        ];
        if ops.len() != declarations.len() {
            return Err(unsupported(node));
        }
        for (name, op, fields, result) in declarations {
            let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
            let sig = &self.ops[id];
            let input = match fields {
                [one] => sig.input == *one,
                _ => sig.payload.flat_tuple(fields),
            };
            if !input || sig.output != result {
                return Err(unsupported(node));
            }
            self.hosts.insert(id, HostOp::Hdf5(op, None));
        }
        Ok(())
    }
}
