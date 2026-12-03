# Focused C602 S5a verification

This verifies a new fixed proposition, not its universal proof. Major
supporting checks: actual canonical Spare gives a nonempty premise and an
application of the frozen proposition; two different matching role owners
and two distinct same-role impl owners remain in the seat roster. A
well-scoped original can have no eligible list implementation. Ordinary
S4 solving builds the actual receiver from its own item; typed row
ordinals are tied to storage; expected outputs, payloads and call operands
do not affect root candidacy when ordinary inputs agree.

All recent source dependencies were fetched at the fixed starting ref by
Git blob; the import closure has 4,455 predecessor sources. The matching
cache covers 4,371; rebuilt 84. Strict official Lean 4.35.0, -j 1
--trust=0 -DwarningAsError=true. No whole Lake or aggregate Audit.

The Rust parser ROW archive is the fixed C599 production parser output
from work pin 7b6e584e5c4c1d58ee7aee349864313864912543. Archive pins are
given separately. C602 does not rebuild Rust. gen602.py computes every
expected seat from authored byte ranges and parser tokens, not from Lean's
output; its role/method/head extraction is cross-checked with original
source spelling. Run as:
`python3 gen602.py ARCHIVE/fixtures ARCHIVE/parser-rows.txt Corpus602.lean corpus-oracle.json`.
The resulting fixture module is auxiliary (not in aggregate). The final
replay tests ingress from the original bytes and checks seat order,
original file/call, and exact typed declaration owners/ordinals.
The matched and mismatched associated expectations survive in their
original typed where clauses but produce the same method roster.
A separate synthesizer checks differently sized canonical inputs, including
no eligible seat, repeated matching impls and call placement before and
after role blocks under this file-global scoping fragment. These are Lean
execution tests, not fresh Rust parser runs.

No next-stage physical inspection, K2, dictionary, output writes, release,
signed solve, full method-priority ladder or whole NoFalseRejection proved.

Stage C additionally reruns the source-first checker on exact archive bytes,
rejects 475 mutated claimed rosters, and distinguishes source relocation
from body changes that leave the candidate roster unchanged. Use
replay-C.sh.txt after replay602.sh.txt. Scope and pinned dependency facts
are in scope-matrix.md and dependency-manifest.json.

Stage D proves the exact finite syntactic instance family of a canonical list
head and that two such declaration patterns have common instances at every
item. This is not a nominal semantic matcher or a claim about where
satisfiability. Audit D is a separate strict check.
