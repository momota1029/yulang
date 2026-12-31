// Included in the diagnostic copy of lanes/stateful/native.rs only.
fn compare(input: &cranelift_codegen::ir::Function) {
    use cranelift_jit::JITBuilder;
    use cranelift_module::default_libcall_names;
    use std::time::Instant;

    for round in 0..=9 {
        for second in [false, true] {
            let ends = second ^ (round % 2 == 1);
            let start = Instant::now();
            let flag = if ends { "false" } else { "true" };
            let flags = [("opt_level", "speed"), ("enable_verifier", flag)];
            let builder = JITBuilder::with_flags(&flags, default_libcall_names()).unwrap();
            let mut module = JITModule::new(builder);
            let setup = start.elapsed();
            let id = module
                .declare_function("yu_local", Linkage::Local, &input.signature)
                .unwrap();
            let mut ctx = module.make_context();
            ctx.func = input.clone();
            let ready = start.elapsed();
            if ends {
                ctx.verify(module.isa()).unwrap();
            }
            let verified = start.elapsed();
            module.define_function(id, &mut ctx).unwrap();
            let defined = start.elapsed();
            if ends {
                ctx.verify(module.isa()).unwrap();
            }
            let checked = start.elapsed();
            module.finalize_definitions().unwrap();
            let done = start.elapsed();
            let bytes = ctx.compiled_code().unwrap().code_buffer();
            let file = if ends { "ends.bin" } else { "full.bin" };
            if round == 0 {
                std::fs::write(file, bytes).unwrap();
            } else {
                assert_eq!(bytes, std::fs::read(file).unwrap());
            }
            eprintln!(
                "compare {round} {flag} {} {} {} {} {} {} {}",
                setup.as_nanos(),
                (ready - setup).as_nanos(),
                (verified - ready).as_nanos(),
                (defined - verified).as_nanos(),
                (checked - defined).as_nanos(),
                (done - checked).as_nanos(),
                bytes.len()
            );
            // SAFETY: the diagnostic never calls or publishes this function.
            unsafe { module.free_memory() };
        }
    }
    assert_eq!(
        std::fs::read("ends.bin").unwrap(),
        std::fs::read("full.bin").unwrap()
    );
}
