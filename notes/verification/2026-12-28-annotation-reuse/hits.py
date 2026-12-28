"""Count successful reuse in a disposable debug checkout. Run separately from timing."""
from pathlib import Path

script = Path("crates/yu-core/src/effect/nominal/syntax/script")


def insert(file, needle, line, count=1):
    path = script / file
    text = path.read_text()
    assert text.count(needle) == count
    path.write_text(text.replace(needle, line + "\n" + needle))


# Two other calls to expect_target handle fresh resolutions.
insert("product.rs",
       "            return self.expect_target(arg, target, ty, site);\n        }\n        let green = ty.green();",
       '            eprintln!("CH {}", match target { AnnotationTarget::Scalar(_) => "scalar", AnnotationTarget::Structure(_) => "structure" });')
insert("product.rs", "                self.annotations.remember(ty, target);",
       '                eprintln!("CM {}", match target { AnnotationTarget::Scalar(_) => "scalar", AnnotationTarget::Structure(_) => "structure" });', 2)
insert("lists/columns.rs", "            fields.extend_from_slice(&layout.leaves);",
       '            eprintln!("CH column");')
insert("lists/columns.rs", "        Some(fields.len())", '        eprintln!("CM column");')
