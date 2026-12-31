//! Each emitter fills one function and returns its local symbol. Only
//! this boundary can make the code executable or expose an entry point.
use cranelift_codegen::ir::{UserFuncName, types::I64};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

pub(in super::super::super) struct Function {
    module: Option<JITModule>,
    id: FuncId,
}

impl Function {
    pub(in super::super::super) fn new(
        emit: impl FnOnce(&mut FunctionBuilder) -> Option<&'static str>,
    ) -> Option<Self> {
        Self::with_size(emit).map(|(function, _)| function)
    }

    pub(in super::super::super) fn with_size(
        emit: impl FnOnce(&mut FunctionBuilder) -> Option<&'static str>,
    ) -> Option<(Self, usize)> {
        build(emit, cfg!(debug_assertions))
    }

    pub(in super::super::super) fn pointer(&self) -> Option<*const u8> {
        Some(self.module.as_ref()?.get_finalized_function(self.id))
    }
}

fn build(
    emit: impl FnOnce(&mut FunctionBuilder) -> Option<&'static str>,
    check_passes: bool,
) -> Option<(Function, usize)> {
    let verifier = if check_passes { "true" } else { "false" };
    let builder = JITBuilder::with_flags(
        &[("opt_level", "speed"), ("enable_verifier", verifier)],
        default_libcall_names(),
    )
    .ok()?;
    let mut module = JITModule::new(builder);
    let Some((id, bytes)) = compile(&mut module, emit) else {
        // SAFETY: no entry escapes a failed build, including rejection
        // after code generation but before finalization.
        unsafe { module.free_memory() };
        return None;
    };
    Some((
        Function {
            module: Some(module),
            id,
        },
        bytes,
    ))
}

fn compile(
    module: &mut JITModule,
    emit: impl FnOnce(&mut FunctionBuilder) -> Option<&'static str>,
) -> Option<(FuncId, usize)> {
    let target = module.target_config();
    if target.pointer_type() != I64 {
        return None;
    }
    let mut ctx = module.make_context();
    let mut frontend = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut frontend);
    let name = emit(&mut f)?;
    f.seal_all_blocks();
    f.finalize(target);
    let id = module
        .declare_function(name, Linkage::Local, &ctx.func.signature)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());

    // With per-pass checks Cranelift verifies both of these forms itself.
    // Otherwise check our input before lowering and the optimized IR
    // before publishing code. Neither path trusts unchecked emitter IR.
    let check_ends = !module.isa().flags().enable_verifier();
    if check_ends {
        ctx.verify(module.isa()).ok()?;
    }
    module.define_function(id, &mut ctx).ok()?;
    if check_ends {
        ctx.verify(module.isa()).ok()?;
    }
    module.finalize_definitions().ok()?;
    Some((id, ctx.compiled_code()?.code_buffer().len()))
}

impl Drop for Function {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: all entries are synchronous and private to the VM.
            unsafe { module.free_memory() };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::{AbiParam, InstBuilder};

    #[test]
    fn both_verification_modes_reject_a_wrong_return_before_publication() {
        for check_passes in [false, true] {
            for valid in [false, true] {
                let result = build(
                    |f| {
                        f.func.signature.returns.push(AbiParam::new(I64));
                        let entry = f.create_block();
                        f.switch_to_block(entry);
                        if valid {
                            let value = f.ins().iconst(I64, 9);
                            f.ins().return_(&[value]);
                        } else {
                            f.ins().return_(&[]);
                        }
                        Some("yu_result")
                    },
                    check_passes,
                );
                assert_eq!(result.is_some(), valid);
                if let Some((function, bytes)) = result {
                    assert!(bytes > 0);
                    assert!(function.pointer().is_some());
                }
            }
        }
    }
}
