"""Measure one real compilation, then replay its exact CLIF in both configurations."""
from pathlib import Path
import sys

machine = Path(sys.argv[1]) / 'crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine'
native = machine / 'lanes/native.rs'
rows = machine / 'lanes/stateful/native.rs'


def replace(path, before, after):
    src = path.read_text()
    assert src.count(before) == 1
    path.write_text(src.replace(before, after))


replace(native, 'let builder = JITBuilder::with_flags(',
        'let probe_start = std::time::Instant::now(); let builder = JITBuilder::with_flags(')
replace(native, 'let Some(id) = compile(&mut module) else {',
        'let setup = probe_start.elapsed(); let Some(id) = compile(&mut module) else {')
replace(native, 'module: Some(module),',
        'module: { eprintln!("setup {}",setup.as_nanos()); Some(module) },')
replace(rows, 'let target = module.target_config();',
        'let probe_start = std::time::Instant::now(); let target = module.target_config();')
replace(rows, 'module.define_function(id, &mut ctx).ok()?;', '''
    let built = probe_start.elapsed();
    let f = ctx.func.clone();
    let ready = probe_start.elapsed();
    module.define_function(id, &mut ctx).ok()?;
    let defined = probe_start.elapsed();''')
replace(rows, 'module.finalize_definitions().ok()?;', '''
    module.finalize_definitions().ok()?;
    let done = probe_start.elapsed();
    eprintln!("entry {} {} {} {} {} {}",built.as_nanos(), (defined-ready).as_nanos(),
              (done-defined).as_nanos(), f.dfg.num_insts(),f.dfg.num_blocks(),
              ctx.compiled_code()?.code_buffer().len());
    std::fs::write("input.clif",f.display().to_string()).unwrap();
    compare(&f);''')
with rows.open('a') as stream:
    stream.write(Path(__file__).with_name('probe.rs').read_text())
