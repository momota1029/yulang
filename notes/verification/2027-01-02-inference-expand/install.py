"""Patch a private archive only, abort on a changed anchor."""

import shutil
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"
a = s / "apply.rs"
dag = s / "apply/dag.rs"
sc = s / "scalar_calls.rs"


def sub(p, x, y, n=1):
    text = p.read_text()
    assert text.count(x) == n, (x, text.count(x))
    p.write_text(text.replace(x, y))


def before(p, x, y):
    sub(p, x, y + "\n" + x)


def after(p, x, y):
    sub(p, x, x + "\n" + y)


def prepend(p, items):
    for x, y in items:
        before(p, x, y)


shutil.copyfile(here / "probe.rs", s / "probe.rs")
after(s.with_suffix(".rs"), "mod scalar_calls;", "mod probe;")
before(
    s.with_suffix(".rs"),
    "let link = self.link_script(&surface, file, false, None, None)?;\n        let mut report = Vec::new();",
    "probe::reset();",
)
before(
    s.with_suffix(".rs"),
    "Ok((warnings, report))\n    }\n\n    fn check_linked(",
    "probe::flush();",
)
sub(
    a,
    """        if self.calls.is_some() {
            return self.check_call(f, local, bound_at, site);
        }
        self.expand_call(f, local, bound_at, site)""",
    """        probe::start(self,f,&local,site);
        let result=if self.calls.is_some() {
            self.check_call(f, local, bound_at, site)
        }else{
            self.expand_call(f,local,bound_at,site)
        };
        probe::end(self,&result);
        result""",
)
prepend(
    a,
    [
        (
            "return self.abstract_body(s, f, local, bound_at, site);",
            'probe::stage(1);probe::route("erased");',
        ),
        ("let pending = match self.scalar_call(f, &mut local)", "probe::stage(2);"),
        (
            "self.function_numbers(f, &mut local);",
            'probe::stage(3);probe::route(if pending.is_some() {"prepare"}else{"body"});',
        ),
        (
            "let first = self.effects.pending();\n        let v = if let Some(scheme)",
            "probe::stage(4);",
        ),
        ("self.effects.locate_sends(first, &f.body, site);", "probe::stage(5);"),
        (
            "Ok(match pending {\n            Some(start) => start.finish(self, f, result),",
            "probe::stage(6);",
        ),
    ],
)
sub(
    a,
    "scalar_calls::Action::Reuse(result) => return Ok(result),",
    'scalar_calls::Action::Reuse(result) => {probe::route("reuse");return Ok(result)},',
)
after(
    dag,
    "let Some(input) = Input::bind(self, f, &local) else {",
    'probe::dag("unbound");',
)
before(
    dag,
    "return Ok(value);\n        }\n        // Invalidate a parent",
    'probe::dag("hit");',
)
after(
    dag, "let mut value = self.expand_call(f, local, bound, site);", "probe::stage(0);"
)
after(
    dag,
    "let children = self.calls.as_mut().unwrap().recording.take();",
    """probe::dag(if children.is_none() {"child"} else if before!=state(self) {"state"} else {"reject"});""",
)
after(dag, "table.ready.insert(key, saved);", 'probe::dag("save");')
before(
    s / "apply/dag/scalar.rs", "if !self.shape.scalars() {", 'probe::dag("non-scalar");'
)
prepend(
    s / "apply/dag/scalar.rs",
    [
        ("let candidate = Candidate::inspect(", 'probe::dag("candidate");'),
        ("let mut code = Private {", 'probe::dag("private");'),
        ("let origin = syntax.expr(d, &f.body)?;", 'probe::dag("syntax");'),
        (
            "let output = candidate.certify(&self.leaves, start, origin)?;",
            'probe::dag("product");',
        ),
    ],
)
# The reason codes reflect the original return sites, with the same precedence.
sub(
    sc,
    "let ordinary = Action::Compile(None);",
    "let ordinary = |reason| {probe::scalar(reason);Action::Compile(None)};",
)
text = sc.read_text()
start = text.index("        if (!f.module_binding")
end = text.index("        let input = self.cells.len();", start)
t = text[start:end]
for reason in [
    "flags",
    "layout",
    "result",
    "tuple",
    "params",
    "unsupported",
    "numeric",
    "sources",
    "different",
    "seed",
    "inputs",
]:
    assert "ordinary" in t
    t = t.replace("ordinary", f'ordinary("{reason}")', 1).replace(
        'ordinary("', 'marked("', 1
    )
assert "ordinary" not in t, t
sub(sc, text[start:end], t.replace('marked("', 'ordinary("'))
before(
    sc,
    "Inputs::new(local, layout)\n            }\n            Some(Entry::First",
    'probe::scalar("depth");',
)
before(
    sc,
    "return Action::Reuse(b.emit(self, &sources));",
    """probe::scalar(match b.code {
    Code::Shared(..)=>"shared", Code::Inline(..)=>"inline",Code::Record(..)=>"record",
});""",
)
before(
    sc,
    "let value = match body.as_ref().map(|b| &b.code) {",
    """probe::scalar(match body.as_ref().map(|b|&b.code){
    Some(Code::Shared(..))=>"make-shared", Some(Code::Inline(..))=>"make-inline",
    Some(Code::Record(..))=>"make-record", None=>"failed"
});""",
)
