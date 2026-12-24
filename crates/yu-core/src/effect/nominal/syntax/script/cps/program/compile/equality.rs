//! §6.2. A user comparison is an ordinary function with its own call
//! frame. Emit a single loop for lists that can reach such a member.
//! Each element comparison can in turn enter this loop or a member.
use super::*;
use bindings::Param;

impl Compiler<'_> {
    pub(super) fn collection_equality(&mut self) -> Check<()> {
        let facts = self.facts;
        if facts.equal_elements.is_empty() && facts.equal_tags.is_empty() {
            return Ok(());
        }
        for layout in &mut self.p.layouts {
            if let Some(body) = facts.equal_elements.get(layout.name.as_ref()) {
                let id = self.members.entries[body];
                Arc::get_mut(layout)
                    .ok_or_else(|| unsupported(body))?
                    .comparison = Some(id);
            }
        }

        let params = [Param::name("_"), Param::name("_")];
        let id = self.reserve(&params);
        self.function_code(id, &params, None, None, 0, |c| {
            let (x, y) = (Src::Local(1), Src::Local(2));
            let n = c.project(c.top, x, Projection::Length);
            let cursor = c.top;
            let m = c.project(cursor, y, Projection::Length);
            let size = c.produce(cursor, Instr::Binary(cursor, Arithmetic::Eq, n, m));
            let mismatch = c.emit(Instr::Unless(size, 0));

            let i = c.place(cursor, Src::Small(0));
            let head = c.p.code.len();
            let tmp = c.top;
            let more = c.produce(tmp, Instr::Binary(tmp, Arithmetic::Less, i, n));
            let done = c.emit(Instr::Unless(more, 0));
            let a = c.produce(tmp, Instr::Index(tmp, x, i));
            let b = c.produce(tmp + 1, Instr::Index(tmp + 1, y, i));
            let pair = c.produce(tmp, Instr::Binary(tmp, Arithmetic::Eq, a, b));
            let different = c.emit(Instr::Unless(pair, 0));
            c.produce(
                cursor,
                Instr::Binary(cursor, Arithmetic::Add, i, Src::Small(1)),
            );
            c.emit(Instr::Jump(head));

            c.patch(mismatch);
            c.patch(different);
            c.emit(Instr::Return(Src::Bit(false)));
            c.patch(done);
            Ok(Src::Bit(true))
        })?;
        self.p.list_comparison = Some(id);
        Ok(())
    }
}
