"""Derive the typed-input worker from the same precompiled-script harness."""
from pathlib import Path
import sys


def prepare(workers):
    code = (workers / "run.rs").read_text()
    code = code.replace(
        "let options = if let Some(font)",
        "let mut metrics = Vec::new();\n    let options = if let Some(font)",
    )
    code = code.replace("let mut options = vec!", "let options = vec!")
    code = code.replace("options.extend(table.values().map(|v| v.to_string()));",
                        "metrics.extend(table.values());")
    code = code.replace(".run_with_print_options(", ".run_with_print_inputs(")
    code = code.replace("                &options,\n            )",
                        "                yu_core::effect::nominal::syntax::script::PrintInputs::Stream(&options, &metrics),\n            )")
    assert "metrics.extend" in code and "PrintInputs::Stream" in code
    (workers / "metrics.rs").write_text(code)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
