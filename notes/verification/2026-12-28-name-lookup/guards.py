"""Audit each rejected lookup and each recovered scalar tag in a disposable debug tree."""
from pathlib import Path

root = Path("crates/yu-core/src/effect/nominal/syntax")


def observe(file, signature, decision, body, reject, early, label):
    path = root / file
    src = path.read_text()
    begin = src.index(signature)
    end = src.index(" {\n", begin) + 3
    after = src.index(body, end)
    assert decision in src[end:after]
    fn = src[begin:end].split("fn ", 1)[1]
    name = fn.split("(", 1)[0]
    args = "name, site" if name == "local" else "position, name, site"
    miss = {
        "local": "result.is_none()",
        "local_structure": "matches!(result, Ok(None))",
        "imports_reference": "matches!(result, Ok(false))",
    }[name]
    # Wrap the original search, including every diagnostic exit through '?'.
    path.write_text(src[:end] + f'''        if {early}
        let reject = {reject};
        let result = self.unfiltered_{name}({args});
        assert!(!reject || {miss}, "missed {label} {{:?}}", name);
        eprintln!("GUARD {label} {{}} {{}}", reject, !({miss}));
        result
    }}

    fn unfiltered_''' + fn + src[after:])


reject = "self.test_reads.is_none() && !self.constructor_names.may_contain(name)"
observe("modules.rs", "    pub fn local_structure(", "constructor_names",
        "        let key = match position {", reject,
        "self.structures.is_empty() { return Ok(None); }", "linked")
observe("modules.rs", "    pub fn imports_reference(", "constructor_names",
        "        Ok(self.value_key(position,", reject,
        "!self.imported_reference { return Ok(false); }", "reference")
observe("script/text.rs", "    pub(super) fn local(", "member_names",
        "        let root = site.ancestors().last()?", "!self.member_names.may_contain(name)",
        "self.console.is_none() && self.loaded.is_empty() { return None; }", "member")

table = root / "modules/spellings.rs"
src = table.read_text()
get = '''        if !self.may_contain(name) {
            return None;
        }
        self.values.get(name)'''
guard = "        !self.values.is_empty() && self.names.may_contain(name)"
assert src.count(guard) == src.count(get) == 1
src = src.replace(guard, '''        let keep = !self.values.is_empty() && self.names.may_contain(name);
        assert!(keep || self.values.get(name).is_none(), "missing key {:?}", name);
        keep''')
table.write_text(src.replace(get, '''        let reject = !self.may_contain(name);
        let result = self.values.get(name);
        assert!(!reject || result.is_none(), "lost {:?} from {}",name, std::any::type_name::<V>());
        eprintln!("GUARD {} {} {}",std::any::type_name::<V>(),reject,result.is_some());
        result'''))

# Compare directly with the eager rule, preserving local Some(None).
path = root / "script/rows/graph/representations.rs"
src = path.read_text()
start = src.index("    pub(in super::super::super) fn apply_scoped_representation(")
i = src.index("        if local.is_some()", start)
j = src.index("    }\n}", i)
call = "value.recover_representation(|| {"
assert src[i:j].count(call) == 1
body = src[i:j].replace(call, call + "\n                read = true;")
path.write_text(src[:i] + '''        let before = value.scalar_tag();
        let expected = if matches!(value, Data::Scalar(..) | Data::Inferred(..)) {
            let key = local.and_then(|p| p.lookup(node)).unwrap_or_else(|| {
                self.decisions.representations.get(node).copied().filter(|b| matches!(b, Base::Rat | Base::Float))
            });
            before.recover(key)
        } else {
            before
        };
        let mut read = false;
''' + body + '''        assert!(value.scalar_tag() == expected);
        eprintln!("TAG {} {} {}", read, before != expected, local.is_some());
''' + src[j:])
