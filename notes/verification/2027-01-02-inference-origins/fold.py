"""Second diagnostic. Add only the standard Fold.map target to the terminal index."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
p = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/study.rs"
s = p.read_text()
mark = "        let previous = history.borrow().clone();"
assert s.count(mark) == 1
p.write_text(s.replace(mark, """
        if cut.is_none() && delta() && binders::extended() {
            if let Some(f)=d.bundled.imported("std::data::list::map_fold").and_then(Data::row_definition) {
                let slot=std::ptr::from_ref(&f.inferred);
                let added=!self.index.addresses.contains_key(&slot);
                if added {
                    assert!(!self.index.declarations.contains_key(&f.body));
                    Rc::make_mut(&mut self.index).register(f);
                }
                eprintln!("fold-index {}",added as u8);
            } else {
                eprintln!("fold-index absent");
            }
        }
""" + mark))
