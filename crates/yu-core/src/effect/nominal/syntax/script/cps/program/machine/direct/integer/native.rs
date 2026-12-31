//! One loop header holds all arguments of a committed tail call.
//! A failed check exits with those arguments, including on a partial
//! evaluation of the next call (RegisterLoops.resume).
use super::*;
use cranelift_codegen::ir::{
    AbiParam, BlockArg, InstBuilder, MemFlagsData, Value as Reg, condcodes::IntCC, types::I64,
};
use cranelift_frontend::FunctionBuilder;
use lanes::native::{Function, emit};

#[derive(Default)]
pub(in super::super::super) struct Cache(Vec<Site>);

struct Site {
    key: (usize, usize, usize),
    function: Option<Function>,
}

const WARMUP: usize = 8192;

pub(super) fn run<const TRACE: bool>(
    path: &mut Path,
    start: usize,
    end: usize,
    lanes: &mut Option<Box<lanes::Engine>>,
) -> usize {
    // The engine belongs to a single execution of an immutable program.
    // Path::read chooses each branch using only its target and end.
    // All immediates come from the same instructions, never from arguments.
    let key = (start, end, path.args.len());
    if let Some(engine) = lanes {
        let sites = &engine.tails.0;
        if let Some(site) = sites.iter().find(|s| s.key == key) {
            return site.call(path).unwrap_or_else(|| path.portable::<TRACE>());
        }
        if sites.len() >= 8 {
            return path.portable::<TRACE>();
        }
    }
    // Short calls need no JIT state. A failed compilation also
    // occupies a slot, bounding the number of attempts per execution.
    for i in 0..WARMUP {
        if path.advance().is_none() {
            return i;
        }
    }
    let site = Site {
        key,
        function: Function::new(|f| compile(f, path)),
    };
    let rest = site.call(path).unwrap_or_else(|| path.portable::<TRACE>());
    lanes
        .get_or_insert_with(Default::default)
        .tails
        .0
        .push(site);
    WARMUP + rest
}

type Entry = unsafe extern "C" fn(*mut i64) -> usize;

impl Site {
    fn call(&self, path: &mut Path) -> Option<usize> {
        let ptr = self.function.as_ref()?.pointer()?;
        // SAFETY: compile emits a C function with one pointer and a
        // 64-bit count result. It loads and stores only the first 1..=4
        // words of this initialized private array at static offsets.
        // The module owns the synchronous entry. No pointer escapes.
        let run = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        Some(unsafe { run(path.values.as_mut_ptr()) })
    }
}

fn compile(f: &mut FunctionBuilder, path: &Path) -> Option<&'static str> {
    let arity = path.args.len();
    if !(1..=4).contains(&arity) || path.ops.is_empty() {
        return None;
    }
    let sig = &mut f.func.signature;
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let entry = f.create_block();
    let head = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let bank = f.block_params(entry)[0];
    let mut args = vec![BlockArg::from(f.ins().iconst(I64, 0))];
    let count = f.append_block_param(head, I64);
    let mut slots = [None; 256];
    for (i, slot) in slots[..arity].iter_mut().enumerate() {
        let x = f.ins().load(I64, MemFlagsData::new(), bank, (i * 8) as i32);
        args.push(x.into());
        *slot = Some(f.append_block_param(head, I64));
    }
    f.ins().jump(head, &args);
    f.switch_to_block(head);
    // Each operand is a parameter, an earlier result, or a literal
    // assigned its own fresh slot by Path::read.
    let read = |f: &mut FunctionBuilder, slots: &[Option<Reg>; 256], i: u8| {
        slots[i as usize].unwrap_or_else(|| f.ins().iconst(I64, path.values[i as usize]))
    };
    for step in &path.ops {
        let x = read(f, &slots, step.x);
        let y = read(f, &slots, step.y);
        let result = match step.op {
            Op::Divide(kind) => emit::divide(f, done, kind, x, y),
            Op::Guard(test, expected) => {
                let value = emit::integer(f, done, test, x, y)?;
                let changed = f
                    .ins()
                    .icmp_imm_s(IntCC::NotEqual, value, i64::from(expected));
                emit::reject(f, done, changed);
                continue;
            }
            Op::Add => emit::integer(f, done, Arithmetic::Add, x, y)?,
            Op::Sub => emit::integer(f, done, Arithmetic::Sub, x, y)?,
            Op::Mul => emit::integer(f, done, Arithmetic::Mul, x, y)?,
        };
        slots[step.dst as usize] = Some(result);
    }
    // Passing all fields on the same edge gives simultaneous assignment.
    args[0] = f.ins().iadd_imm_s(count, 1).into();
    for (arg, &src) in args[1..].iter_mut().zip(&path.args) {
        *arg = read(f, &slots, src).into();
    }
    f.ins().jump(head, &args);
    f.switch_to_block(done);
    for (i, &slot) in slots[..arity].iter().enumerate() {
        f.ins()
            .store(MemFlagsData::new(), slot?, bank, (i * 8) as i32);
    }
    f.ins().return_(&[count]);
    Some("yu_tail")
}

#[cfg(test)]
mod tests;
