# I-134 C657: ordinary non-selection controls

The reader stays unchanged. The input is a list of original file bytes
with paths and an occurrence in the entry file. A loaded row can belong
to the checked, ordered static scope and still be absent from the visible
scope. A no-match/ambiguity result still carries the original earlier
release, but carries no dictionary.

The reusable step separates (1) the written ordinary frontier, (2) clean
static content, complete loaded/visible row roster and the earlier release
with its matching graph, and (3) the independent decision relation. Empty
visible scope with non-inspecting root yields no match. When the two
written visible candidates each capture or match without inspecting a
cycle, either order yields ambiguity. Neither theorem proposes a change to
K2, fallback, or nominal kinds.

Concrete controls must establish the actual byte windows before applying
these steps. A runtime replay is not a kernel proof. I-134 remains
pre-freeze; nothing modifies earlier frozen declarations.

The complete pure input and child keep the same authored head with an
empty actual row and a ready dictionary. For the inactive/ambiguous
cases, all three alternate children and the same original entry reach
the final reader with earlier-release evidence and no dictionary.

The separate literal fallback prototype is described in
[fallback-scope.md](fallback-scope.md). It is additive and deliberately
distinguishes a previous result from a narrower new observation.
[Guard review](guard-review.md) and [old runtime comparison](y2-comparison.md)
explain what cannot yet be folded into a frozen outer theorem.

To repeat the published focused proof tree (no full Lake build):

```sh
bash notes/design/i134-c657/replay.sh SOURCE_ROOT LEAN VERIFIED_C656_OBJECTS OUTPUT
```
