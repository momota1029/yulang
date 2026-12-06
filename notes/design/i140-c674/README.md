# C674 / I-140 — independent name resolution inside the AST judgment

C673's iff quantifies its own AST and its own meaning; the audit does not refute it. In particular the C673 audit's definitional equalities reveal that Header and HeadDeclared share visibleDecls, a missing independence obligation, not a contradictory assignment to that iff. Neither C673 nor C672 changes.

Target: one call, one row-binder scope, one nominal row formal and one monomorphic field, with an empty or named upper row and pure body or one written operation path. Input contains an authored module tree, scope/path and ordered authored binding or import statements. A caller path denotes its containing module, not a preselected declaration. Positions are Fin of the authored row-binder list; no position number in a reference. Family occurrence head is a canonical coding of the resolved absolute written module/act name, never an argument to AST constructors.

First scope is one band, query after both ordinary local bindings, plain paths, and single-name explicit use (optionally as/re-exported). Import targets in this slice are directly declared by authored band-root-relative paths. Not modelling glob, group, import-to-import chains, computed binding evaluation/order, other block positions, companion extensions, or across-band resolver. Mixed repeated receiver kinds are not the same-scope plain-my rebinding case; do not infer a language rule from the slice. A former signature-only receiver is not silently assigned a visibility; model actual my/our/pub binding declarations. Public duplicate-name rejection is local to the name being used; no module-wide well-formedness theorem. Field uniqueness is checked at the selected nominal reference as directed, not imposed on every declaration.

Declarative path/name relation uses recursive child descent, authored entry occurrence and accessibility, nearest *occupied* lexical scope, and last plain-my candidate or a unique visible declaration; named import/local collision fails. These definitions must not call the executable scope traversal, filterMap candidates, lowerer, or solver. The executable traversal uses written paths, recursive module lookup, candidate collection and deterministic selection; named import targets use a direct lookup in the importer's lexical visibility. Prove correspondence separately. Bindings and field/operation guards must be proved against actual declaration occurrences. Quantification is over every AST in this represented syntax and every function from its original binder positions into unrestricted Common.Row, even if name resolution or effect constraints fail. The final proposition compares the declarative meaning to pointwise equality of an instantiated returned row scheme.

## Fixed result

`Dots.I140.C674.ScopedNamedPathAllRowsI140C674` and `all_rows` quantify an
arbitrary authored `Ast` and arbitrary `Positions a → Common.Row`. The
proof factors at `resolve_exact`, then at header, original binder/formal,
operation, and generated-row correspondence; the last step is the existing
`CommonRowHeadSolver.solve_all_instances_exact`. The fixed proposition
does not assume `LookupExact`; `resolve_exact` discharges it for the actual
executable resolver. The old C673 constructor for a bare receiver signature
is not included: a receiver is an explicit binding carrying a parameter name,
written parameter type/upper row, and a constant Boolean right-hand body.
The typing relation is the local boundary on the ordinary arguments, not
an inference theorem for general receiver definitions.

The declaration side uses `Reach` and occurrence-indexed `BindingAt` and
`ImportAt` for path and import provenance. It checks the closest occupied
scope, a unique visible field at the actually resolved nominal, and the
actually resolved act's operation signature and accessibility. These do not
depend on the candidate collectors. The executable side, for example, uses
`follow`, `directs`, `aliases`, and `search`. With both sides retaining
the same original names and tree, replacing only the executable caller
choice by the root makes `runWith dropCaller relay` empty, while the
declarative judgment still holds. This is a fixed-AST independence contrast,
not a source transformation. `familyHead_path_exact` proves that the
Nat adapter identifies exactly equal fully qualified names, including on
arbitrary Unicode spellings, without a precomputed ID or name hash.

Representative written syntax (illustrative; the audit uses corresponding
Lean ASTs, not these exact files parsed by Rust):

~~~yulang
mod left:
    act flip:
        our coin: () -> bool
mod right:
    act flip:
        our coin: () -> bool
mod bridge:
    our use left::flip as renamed
// clients: two successive ordinary my accept bindings,
// first with the empty upper row, then with the named upper row.
// The same operation passed through bridge::renamed demands left's head;
// right::flip::coin() demands right's different head.
~~~

Field uniqueness is checked at the call. Same-name visible duplicates,
missing qualified module/family, hidden module and invalid local-only operation,
wrong signature, duplicate exported bindings, named alias collisions and
wrong nominal declaration identity all reject. The suite also checks the
positive, proper inclusion, unused full row, source-binder reorder and
sharing, empty upper, pure literal, harmless declaration changes,
ordinary last-my rebinding, and private versus exported aliases. See
`lean/Audit/I140C674.lean` for actual constructors, 19 rejected ASTs,
and the quantified exclusion of all solutions for each.
The source snippets are explanatory spellings, not new syntax decisions;
no fresh Yulang2 or Rust parser observation was made.

## Replay

Use official Lean 4.35.0 and the frozen C673 source whose blob is
`7b8a75346d579e14df6c814d49800b5b7da0c081`:

~~~bash
python3 notes/design/i140-c674/replay.py PINNED_REPO LEAN \
  EXACT_C674_LEAN_DIR FROZEN_C673_SOURCE NEW_WORK_DIR
~~~

The stored integration pin and the earlier equivalent whole Lean tree can
be used with `--pin`; the entire Lean tree hash must match. This rebuilds
the focused transitive imports from exact files before the strict
`-j 1 --trust=0 -DwarningAsError=true` audit. Full Lake targets, aggregate
audit execution, Rust parity, Yulang2 parity, glob/group, import-on-import
chains, cross-band visibility, general scope/order and language-wide
soundness/principal typing are not certified by this result.
