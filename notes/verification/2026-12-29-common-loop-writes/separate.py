"""Keep the common bound but issue one store per exit."""
from pathlib import Path
import sys

path = Path(sys.argv[1]) / "crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/native.rs"
source = path.read_text()


def replace_section(text, start, stop, value=""):
    a = text.index(start)
    b = text.index(stop, a)
    return text[:a] + value + text[b:]


source = replace_section(source, "    let shared = if plan.", "    let loop_body = Body")
source = source.replace("        shared,\n", "")
source = replace_section(source, "    if let Some((id, store)) = shared", "    f.switch_to_block(done)")
source = source.replace("    shared: Option<(Slot, Block)>,\n", "")
source = replace_section(source, "        let next = match (self.shared", "        args.push(BlockArg::from(next))")
source = source.replace("BlockArg::from(next)", "BlockArg::from(f.ins().iadd_imm_s(self.pos, 1))")
source = replace_section(source, "        if let Some((_, store)) = self.shared", "        if let Some((id, i, x))")
path.write_text(source)
