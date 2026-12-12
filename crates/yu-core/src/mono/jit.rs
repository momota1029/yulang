//! Native tail dispatch for the linked scalar group (Fresh.Mono.Native).
//! Different calling conventions can enter the same native block.
use super::{Outcome, Program, Scalar, Value, direct::Executable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{ModuleError, default_libcall_names};

mod emit;

pub struct Jit<'a> {
    program: &'a Program,
    jump: Jump,
    _memory: Allocation,
}

#[derive(Debug)]
pub enum Error {
    TooManyBlocks,
    Codegen(Box<ModuleError>),
}

impl From<ModuleError> for Error {
    fn from(e: ModuleError) -> Self {
        Self::Codegen(Box::new(e))
    }
}

impl Program {
    pub fn jit(&self) -> Result<Jit<'_>, Error> {
        if self.code.len() > u32::MAX as usize {
            return Err(Error::TooManyBlocks);
        }
        let builder = JITBuilder::with_flags(&[("opt_level", "speed")], default_libcall_names())?;
        let mut memory = Allocation(Some(JITModule::new(builder)));
        let ptr = emit::compile(memory.0.as_mut().unwrap(), &self.code)?;
        // SAFETY: emit::compile uses the host C ABI with the exact signature
        // of Jump. Finalization has completed and memory is owned by Jit.
        let jump = unsafe { std::mem::transmute::<*const u8, Jump>(ptr) };
        Ok(Jit {
            program: self,
            jump,
            _memory: memory,
        })
    }
}

impl Jit<'_> {
    pub fn run(&self, entry: usize, input: Value, depth: usize) -> Outcome {
        let Some(export) = self.program.entries.get(entry) else {
            return Outcome::Stuck;
        };
        let x = match (export.input, &input) {
            (Scalar::Int, Value::Num(n)) => i64::try_from(n).ok(),
            (Scalar::Bool, Value::Bit(b)) => Some(i64::from(*b)),
            _ => return Outcome::Stuck,
        };
        x.and_then(|word| self.attempt(export.pc as u32, word, depth as u64, export.output))
            .unwrap_or_else(|| self.program.run(entry, input, depth))
    }

    fn attempt(
        &self,
        mut pc: u32,
        mut word: i64,
        mut depth: u64,
        output: Scalar,
    ) -> Option<Outcome> {
        let mut pending = Vec::new();
        let mut out = Record::default();
        loop {
            // SAFETY: generated stores write only fixed fields of this
            // live Record. The function makes no callbacks.
            let exit = unsafe { (self.jump)(pc, depth, word, &mut out) };
            match exit {
                RETRY => return None,
                TIMEOUT => return Some(Outcome::Timeout),
                CHAIN => {
                    pending.push((out.second, out.depth));
                    (pc, depth) = (out.first, out.depth);
                }
                RETURN => match pending.pop() {
                    Some(next) => (pc, depth) = next,
                    None => return Some(output.decode(out.word.into())),
                },
                _ => unreachable!("unknown native exit"),
            }
            word = out.word;
        }
    }
}

pub struct JitClient<'a> {
    executable: &'a Executable,
    group: Jit<'a>,
}

impl Executable {
    pub fn jit(&self) -> Result<JitClient<'_>, Error> {
        Ok(JitClient {
            executable: self,
            group: self.program().jit()?,
        })
    }
}

impl JitClient<'_> {
    pub fn group(&self) -> &Jit<'_> {
        &self.group
    }

    pub fn run(&self, depth: usize) -> Outcome {
        self.executable.evaluate(|i, x| self.group.run(i, x, depth))
    }
}

type Jump = unsafe extern "C" fn(u32, u64, i64, *mut Record) -> u32;

const RETRY: u32 = 0;
const TIMEOUT: u32 = 1;
const RETURN: u32 = 2;
const CHAIN: u32 = 3;

#[repr(C)]
#[derive(Default)]
struct Record {
    word: i64,
    depth: u64,
    first: u32,
    second: u32,
}

struct Allocation(Option<JITModule>);

impl Drop for Allocation {
    fn drop(&mut self) {
        if let Some(module) = self.0.take() {
            // SAFETY: Jit never publishes a code pointer. Exclusive drop
            // cannot overlap an invocation, including on construction errors.
            unsafe { module.free_memory() };
        }
    }
}
