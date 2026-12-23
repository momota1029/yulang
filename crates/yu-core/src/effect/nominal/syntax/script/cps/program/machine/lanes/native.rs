//! Optional machine code for long or repeatedly visited traversals.
//! A kernel never holds a pointer to its arguments or to a VM value.
use super::*;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, UserFuncName, Value as Reg,
    condcodes::IntCC, types::I64,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

mod emit;

#[derive(Default)]
pub(super) struct Cache(Vec<Entry>);

struct Entry {
    code: Kernel,
    slices: [bool; 2],
    pending: usize,
    compiled: Option<Executable>,
}

impl Cache {
    pub(super) fn get(&mut self, code: &Kernel, grid: &Grid) -> Option<&Executable> {
        let slices = [
            matches!(grid.rows, Axis::Values(_)),
            matches!(grid.cols, Axis::Values(_)),
        ];
        let n = grid.height.checked_mul(grid.width)?;
        // Bound both lookup and compilation work per execution.
        let entry = if let Some(i) = self
            .0
            .iter()
            .position(|e| e.slices == slices && e.code == *code)
        {
            &mut self.0[i]
        } else {
            if self.0.len() == 8 {
                return None;
            }
            self.0.push(Entry {
                code: code.clone(),
                slices,
                pending: 32_768,
                compiled: None,
            });
            self.0.last_mut()?
        };
        if entry.pending != 0 {
            entry.pending = entry.pending.saturating_sub(n);
            if entry.pending == 0 {
                entry.compiled = Executable::new(code, slices);
            }
        }
        entry.compiled.as_ref()
    }
}

// Each axis is a slice or an arithmetic range checked at the boundary.
// Lengths, captures and the initial accumulator change on every call.
type RunKernel = unsafe extern "C" fn(
    *const i64,
    *const i64,
    i64,
    usize,
    *const i64,
    i64,
    usize,
    *mut i64,
    *const *const i64,
) -> i64;

pub(super) struct Executable {
    module: Option<JITModule>,
    id: FuncId,
    slices: [bool; 2],
    fold: bool,
    columns: usize,
}

impl Executable {
    fn new(code: &Kernel, slices: [bool; 2]) -> Option<Self> {
        let builder = JITBuilder::with_flags(
            &[("opt_level", "speed"), ("enable_verifier", "true")],
            default_libcall_names(),
        )
        .ok()?;
        let mut module = JITModule::new(builder);
        let columns = code
            .nodes
            .iter()
            .filter_map(|n| match n.op {
                Expr::Column(i) => Some(usize::from(i) + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let Some(id) = compile(&mut module, code, slices, columns) else {
            // SAFETY: no compiled function escaped the failed build.
            unsafe { module.free_memory() };
            return None;
        };
        Some(Self {
            module: Some(module),
            id,
            slices,
            fold: code.fold,
            columns,
        })
    }

    pub(super) fn run(
        &self,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        seed: State,
        out: &mut Vec<i64>,
    ) -> Option<State> {
        let axis = |a: &Axis, n: usize, slice: bool| match a {
            Axis::Range(lo) if !slice => Some((std::ptr::null(), *lo)),
            Axis::Values(xs) if slice && xs.len() == n => Some((xs.as_ptr(), 0)),
            _ => None,
        };
        let n = grid.height.checked_mul(grid.width)?;
        if n == 0 {
            return None;
        }
        let (rows, row) = axis(&grid.rows, grid.height, self.slices[0])?;
        let (cols, col) = axis(&grid.cols, grid.width, self.slices[1])?;
        if grid.columns.len() != self.columns {
            return None;
        }
        let mut pointers = SmallVec::<[*const i64; 4]>::new();
        for values in &grid.columns {
            if values.len() != grid.width {
                return None;
            }
            pointers.push(values.as_ptr());
        }
        let mut result = seed;
        let dst = if self.fold {
            result.as_mut_ptr()
        } else {
            out.try_reserve(n).ok()?;
            out.spare_capacity_mut().as_mut_ptr().cast::<i64>()
        };
        let ptr = self.module.as_ref()?.get_finalized_function(self.id);
        // SAFETY: compile emits a native C function with nine 64-bit
        // arguments. It reads env and nonempty slices of the checked
        // lengths above. A range is never loaded. A fold reads and
        // writes at most MAX_FIELDS initialized words of result. A map
        // never reads dst and writes just the n private results.
        // The table contains exactly one live pointer per imported
        // column. Code uses only a static table offset and the inner
        // counter in 0..width, never an unchecked user index.
        // A failed call discards all these writes with the scratch data.
        let run = unsafe { std::mem::transmute::<*const u8, RunKernel>(ptr) };
        let ok = unsafe {
            run(
                env.as_ptr(),
                rows,
                row,
                grid.height,
                cols,
                col,
                grid.width,
                dst,
                pointers.as_ptr(),
            )
        };
        if ok != 1 {
            return None;
        }
        if !self.fold {
            // SAFETY: try_reserve guaranteed n free slots. The only
            // success edge follows a store at every r*width+c for
            // 0 <= r < height and 0 <= c < width. No partial writes
            // become readable on the failure edge.
            unsafe { out.set_len(out.len() + n) };
        }
        Some(result)
    }
}

impl Drop for Executable {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: the only entry is synchronous and private to run.
            unsafe { module.free_memory() };
        }
    }
}

fn compile(
    module: &mut JITModule,
    code: &Kernel,
    slices: [bool; 2],
    columns: usize,
) -> Option<FuncId> {
    let target = module.target_config();
    let carried = code.carried();
    if target.pointer_type() != I64 || carried > MAX_FIELDS || code.outputs.is_empty() {
        return None;
    }
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params.extend([I64; 9].map(AbiParam::new));
    sig.returns.push(AbiParam::new(I64));
    let id = module
        .declare_function("yu_traverse", Linkage::Local, sig)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut context = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut context);
    let entry = f.create_block();
    let outer = f.create_block();
    let inner = f.create_block();
    let next_row = f.create_block();
    let done = f.create_block();
    let fail = f.create_block();
    f.append_block_params_for_function_params(entry);
    for block in [outer, inner] {
        f.append_block_param(block, I64);
        for node in &code.nodes[..carried] {
            f.append_block_param(block, node.kind.ty());
        }
    }
    f.switch_to_block(entry);
    let &[env, rows, row, height, cols, col, width, dst, table] = f.block_params(entry) else {
        return None;
    };
    let zero = f.ins().iconst(I64, 0);
    let mut values = emit::Values::new(code);
    for i in 0..columns {
        values.columns.push(
            f.ins()
                .load(I64, MemFlagsData::new(), table, (8 * i) as i32),
        );
    }
    emit::Phase::Entry(env).emit(&mut f, fail, code, &mut values)?;
    let mut args: SmallVec<[BlockArg; MAX_FIELDS + 1]> = smallvec::smallvec![zero.into()];
    for i in 0..carried {
        let field = f.ins().load(
            code.nodes[i].kind.ty(),
            MemFlagsData::new(),
            dst,
            (8 * i) as i32,
        );
        args.push(field.into());
    }
    f.ins().jump(outer, &args);

    f.switch_to_block(outer);
    let r = f.block_params(outer)[0];
    for (arg, &field) in args[1..].iter_mut().zip(&f.block_params(outer)[1..]) {
        *arg = field.into();
    }
    let x = axis(&mut f, slices[0], rows, row, r);
    emit::Phase::Row(x).emit(&mut f, fail, code, &mut values)?;
    f.ins().jump(inner, &args);
    f.switch_to_block(inner);
    let c = f.block_params(inner)[0];
    let y = axis(&mut f, slices[1], cols, col, c);
    emit::Phase::Element {
        header: inner,
        item: y,
    }
    .emit(&mut f, fail, code, &mut values)?;
    if code.fold {
        for (arg, &id) in args[1..].iter_mut().zip(&code.outputs) {
            *arg = values.slots[id as usize]?.into();
        }
    } else {
        let result = values.result(&mut f, code, code.outputs[0])?;
        let base = f.ins().imul(r, width);
        let pos = f.ins().iadd(base, c);
        let ptr = address(&mut f, dst, pos);
        f.ins().store(MemFlagsData::new(), result, ptr, 0);
    }
    let next = f.ins().iadd_imm_s(c, 1);
    let more = f.ins().icmp(IntCC::UnsignedLessThan, next, width);
    args[0] = next.into();
    f.ins().brif(more, inner, &args, next_row, &[]);
    f.switch_to_block(next_row);
    let next = f.ins().iadd_imm_s(r, 1);
    let more = f.ins().icmp(IntCC::UnsignedLessThan, next, height);
    args[0] = next.into();
    f.ins().brif(more, outer, &args, done, &[]);
    f.switch_to_block(done);
    if code.fold {
        for (i, &id) in code.outputs.iter().enumerate() {
            let result = values.result(&mut f, code, id)?;
            f.ins()
                .store(MemFlagsData::new(), result, dst, (8 * i) as i32);
        }
    }
    let one = f.ins().iconst(I64, 1);
    f.ins().return_(&[one]);
    f.switch_to_block(fail);
    f.ins().return_(&[zero]);
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(id, &mut ctx).ok()?;
    module.finalize_definitions().ok()?;
    Some(id)
}

fn address(f: &mut FunctionBuilder, ptr: Reg, i: Reg) -> Reg {
    let bytes = f.ins().ishl_imm_u(i, 3);
    f.ins().iadd(ptr, bytes)
}

fn axis(f: &mut FunctionBuilder, slice: bool, ptr: Reg, start: Reg, i: Reg) -> Reg {
    if slice {
        let at = address(f, ptr, i);
        f.ins().load(I64, MemFlagsData::new(), at, 0)
    } else {
        f.ins().iadd(start, i)
    }
}

#[cfg(test)]
mod tests;
