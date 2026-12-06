# I-139 / C673 — declarations, named relay, and original positions

## Fixed boundary

The new proposition is `Dots.I139.C673.ScopedDeclaredAstRelayAllRowsI139C673`; its proof is `all_rows`. Its inputs are a declaration-bearing module tree, an ordered single lexical scope of explicitly declared row binders, one named call with one nominal argument, and an arbitrary meaning-level assignment `a.rowDeclarations` positions → `Common.Row`. The execution side does **not** take the assignment; it is quantified in the theorem. Declaration lookup uses the names and trusted visibility of the AST, not supplied selected declarations or precomputed solver data. The old C672 statement and files are not edited.

The reachable declarations in this deliberately small AST are unqualified, already visible in the requesting scope. Visibility of a child is gated by all ancestor modules; duplicate visible occurrences count separately even when their records are equal. Nonrecursive nominal declarations have one explicitly declared row formal. The selected named field must be a single visible monomorphic `() → Bool` with that return row; unrelated fields need not have this shape. The actual nominal name must equal the nominal name in the resolved receiver's ordinary-parameter signature. This is not role selection, import/export or alias-resolution, nested lexical shadowing, general closed non-empty uppers, handler typing, or production parser/typechecker verification. A family symbol is a stable authored name token of the trusted AST, not a solver slot or lookup result. No raw-source parser/lexer/CST work is resumed; the C672 report's old byte-state next step is withdrawn by I-139.

## Independent judgment / executable alignment

| Original evidence | Independent judgment | Executable field / guard |
|---|---|---|
| Visible declaration tree with named receiver | `VisibleAt`, multiplicity-sensitive `UniqueHit` for receiver name | `visibleDecls`, `receiverMatches`, singleton lookup |
| Receiver's parameter signature and nominal declaration | `Header`: nominal names agree, unique visible nominal declaration | `headerCheck`: name agreement and `nominalMatches` |
| Named field, declared row formal and monomorphic skeleton | `Header`: the selected visible occurrence has the name and specified formal | `fieldMatches`; reject duplicates or mismatched return formal |
| Authored row binder declarations and each occurrence | `Binds`, `UpperDeclared`; exact original declaration-domain index | `binderMatches` over the positions enumerated from the binder declarations; one lexical scope rejects duplicate names |
| Literal or direct operation, with separate family and operation names | `HeadDeclared` plus `EffectHolds` | `headCheck` checks visible family and operation and pure monomorphic signature, then generates the one authored family occurrence only for a call |
| Actual row included in expected variable row or explicit pure bound | `UpperHolds` on arbitrary rows | `generate`: one directed inclusion or purity constraint |
| Complete set of satisfying authored rows | `meaning`, no call to lowering or solver | `run` and all scheme instances, joined by `generated_exact` and `solve_all_instances_exact` |

`UniqueHit` has separate head/skip rules. Its correspondence with executable filtering is `hit_exact`, and `visible_exact` states the independent visibility relation. No candidate, winner, K2 decision, dictionary, precomputed endpoint or constraint, solver result, success predicate, or finite-support condition is input. The internal resolved record is existential in the declarative judgment; it is not an input premise.

The quantifier fixes every index in `Fin a.rowDeclarations.length`, including unreferenced declarations, and compares complete assignments by equality. `original_declaration` proves every index has an actual declaration, `no_extra_position` rules out a phantom index at the end, and `same_binder_same_position` prevents two references to one declared name from splitting their position. A fixture permutes only the two binder declarations and exchanges the original positions in both declarative and returned-scheme semantics, not merely in the generated edges.

## Old versus new

The supervisor's independent C672 probes paired unmatched numerical receiver labels, allowed a surplus `Fin` index unrelated to an authored binder, and permitted a differently named field. Their conclusions are **not counterexamples** to the old proposition: its unrestricted equivalence ranges over that older numbered AST, with no resolution premise to falsify. The wider source-provenance obligation was absent. Here an undeclared receiver is rejected, the extra index cannot exist without extending the binder declaration list, and adding a different visible field is intentionally permitted without changing the selected field or entire solution set. A second visible occurrence of the *same* name is rejected. The C672 frozen file and the two supervisor probe files can be replayed unchanged with the new result.

## Focused reproducibility

Run `python3 notes/design/i139-c673/replay.py <pinned-git-checkout> <Lean-4.35.0-binary>` from the result checkout. The script builds the 43 repository imports of `CommonRowHeadSolver` freshly in a temporary directory and checks the new module and the separate `Audit.I139C673` import. The primary GitHub pin is `39d92e1168f693ada2279980839238530bcaa731`; its entire `lean` subtree SHA is `2f04d99a36301dc5135cb54c0d37ccefd314a414`, identical to the locally retained pin `5000431825d0f1bb0aac32d4f765054f8a57eaa2` on GitHub. The exact-tree alternative is explicitly selected by `--equivalent-lean-tree` and checked before extraction. Optional `--old-audit-inputs` takes the three exact blobs named in the script (C672 module from `3154f6ee55dd7b19733d73aa448cf1226579e815` and supervisor Fixtures/Probes from the I-139 integration pin).

This exact focused check does not touch the older combined root registries: on the inherited public branch the combined `Audit.lean` has imports after existing commands. The new theorem is registered in the independent focused `lean/Audit/I139C673.lean` target, not by adding another late import to that inherited aggregate. No full-root Lake result is claimed.
