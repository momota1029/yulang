"""Add nested timers to a private source archive, using the previous clock."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p/'.git').exists() for p in (root, *root.parents))
lib = root/'crates/yu-core/src'
src = lib/'effect/nominal/syntax'
rows = src/'script/rows'
clock = Path(__file__).resolve().parent.parent/'2027-01-02-inference-templates/clock.rs'
(lib/'template_clock.rs').write_text(clock.read_text().replace('150000', '600000'))
with (lib/'lib.rs').open('a') as f:
    f.write('\npub mod template_clock;\n')


def enter(code):
    return f"let _timer = crate::template_clock::enter(b'{code}');"


def frame(path, key, code):
    path = path.with_suffix('.rs')
    s = path.read_text()
    token = 'fn ' + key
    assert s.count(token) == 1, (path, token, s.count(token))
    i = s.index('{', s.index(token)) + 1
    path.write_text(s[:i] + '\n' + enter(code) + '\n' + s[i:])


for name, tag in [
    ('solve_component(', 'C'), ('expr(', 'E'), ('chain(', 'H'), ('chain_parts(', 'T'),
    ('group(', 'G'), ('operand(', 'O'), ('apply(', 'A'), ('infix_result(', 'I'),
    ('argument(', 'X'), ('read_port(', 'L'), ('global_target(', 'U'),
]:
    frame(rows/'source', name, tag)
for name, tag in [('ordered_operand(', 'R'), ('actual_computation(', 'V')]:
    frame(rows/'source/immediate_rows', name, tag)
frame(rows/'graph', 'arithmetic_at(', 'B')
frame(rows/'graph', 'apply_stage(', 'F')
frame(rows/'graph/operators', 'comparison(', 'Q')
frame(rows/'defaults', 'solve_from(', 'S')
frame(src/'branch/condition', 'parse_in<', 'P')


def replace(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, (path,old)
    path.write_text(s.replace(old,new))


p = rows/'source.rs'
replace(p, 'let nodes: smallvec::SmallVec<[Node; 3]> = n.children().collect();',
        'let nodes: smallvec::SmallVec<[Node; 3]> = { ' + enter('N') + ' n.children().collect() };')
a = p.read_text()
i = a.index('let node = self', a.index('fn infix_result('))
j = a.index('if let Some(node) = node', i)
old = a[i:j]
# Tag the lookup on exit. The shape and visibility tests keep their short circuit.
lookup = old.replace(
    'self.d.shapes.contains_key(owner) && f.visible_at(origin, &self.d.attached.bands)',
    """saw = true;
                if !self.d.shapes.contains_key(owner) { return false; }
                nominal = true;
                f.visible_at(origin, &self.d.attached.bands)""")
assert 'saw = true' in lookup
replace(p, old, """
        let (mut saw, mut nominal) = (false, false);
        let lookup = crate::template_clock::enter(b'm');
        """ + lookup + """
        lookup.finish_as(if node.is_some() { b'd' } else if nominal { b'h' }
                         else if saw { b'y' } else { b'm' });
        """)
replace(lib/'template_clock.rs', 'impl Drop for Timer {', """
impl Timer {
    pub fn finish_as(self, code: u8) {
        LOG.with_borrow_mut(|v| v[self.0].tag = code);
    }
}
impl Drop for Timer {""")

# Additional scopes on the second build lie outside condition::parse_in.
# Split the large apply scope, retaining the original parent for each label.
if '--apply' in sys.argv:
    for name, tag in [('local_target(', 'l'), ('resolve(', 'r'), ('global_call(', 'g')]:
        frame(rows/'source', name, tag)
    frame(src/'script/text','local_constructor(', 'c')
    frame(src/'script','global_entry(', 'e')
    frame(src/'modules','value_key(', 'k')
    frame(src/'modules','imports_reference(', 'f')

if '--component' in sys.argv:
    # Subdivide the original C frame without moving any declarations or drops.
    a = p.read_text()
    i = a.index('fn solve_component(')
    j = a.index('fn bind_parameter(',i)
    part = a[i:j]
    for old, code, prev in [
        ('let mut locals = HashMap::new();', 'J', False),
        ('let mut dots = Vec::new();', 'W', True),
        ('let valid = handler::collected_body(', 'Y', True),
        ('let dispatch = g.prepare_dispatch(', 'D', True),
        ('let schemes = bodies', 'Z', True),
    ]:
        assert part.count(old) == 1
        marker = ('drop(stage); ' if prev else '') + f"let stage = crate::template_clock::enter(b'{code}');"
        part = part.replace(old, marker+'\n    '+old)
    part = part.replace('    #[cfg(test)]\n    let schemes = schemes.map(', '    drop(stage);\n    #[cfg(test)]\n    let schemes = schemes.map(')
    p.write_text(a[:i] + part + a[j:])
    frame(rows/'graph/project', 'generalize_shared(', 'M')
    frame(rows/'source/handler', 'collected_body(', 'K')
    frame(rows/'source/local', 'local_functions(', 'j')
    frame(rows/'graph/closures', 'scalar_bindings(', 's')
    frame(rows/'graph/closures', 'fresh_callbacks(', 'q')
