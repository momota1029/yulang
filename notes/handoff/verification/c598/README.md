# C598 scoped S2 replay

The input to this stage is the original canonical UTF-8 file plus the
zero-based call ordinal. The result is the ordinary append-free raw
prefix and a separate list of raw-output *reservations*. Neither exact
typed declarations, selected dictionaries, principal regular solving
nor later equality writes are inputs or outputs. Equal ordinal lists
here are not evidence that a later output assignment succeeds.

## Focused Lean

Use the repo's pinned official Lean 4.35.0. From the prior verified
C597 closure, run the new modules in import order with
`-j 1 --trust=0 -DwarningAsError=true` and a separate output tree.
The checked core prefix modules are distinct from the executable
corpus fixture. We do not run an entire Lake build or `verify-lean`.

For each logged declaration, `C598Audit.lean.txt` is the focused
axiom-check input; `C598Types.lean.txt` is the type inventory. The
imports added to `lean/Yulang.lean` and public audit lines are append-only.
The concrete theorem consuming `ScopedS2OrdinarySourceLowering598`
assumes *that* frozen overall proposition to instantiate it. The real
fixture's two source premises and all concrete reference conditions are
checked separately, without that assumption.

## From production CST to independent expected prefixes

The Rust binary is the unchanged production `yu-syntax::parse_file`
with the disposable C596/C597 probe front end, not a replacement
parser. Retrieve the parser and lockfile from integration
`c86329001bf87fb3d9283efadb07f925c7b97124` with the 187 recorded
blob pins in C597. Place the probe in a temporary examples path and run:
```sh
cargo build --locked --offline -p yu-syntax --example c596_file_probe
target/debug/examples/c596_file_probe path/to/c598/fixtures/*.yu > parser-rows.txt
python3 path/to/c598/generate598.py path/to/c598/fixtures parser-rows.txt   src/Yulang/GeneralDeclarativeI65I74SurfaceA2S2CorpusData598.lean
```
The generated Lean values must match `CorpusData598.lean.txt`. This
Python projection reads the independently emitted ROW and PART records;
it does not read the Lean syntax tree or use Lean's row allocator.
Replay `CorpusProbe598.lean.txt` with the generated module built
against exact C598 sources. A mismatch produces a nonzero exit.
The two equal-width source controls are in `contrast/` and separately
checked by the production probe and the Lean contrast proof.
The source mutations are controlled changes to certificate records,
not evidence about Rust parsing arbitrary inputs.

## Pending for the next S2 cycle

The exact full theorem remains frozen and is not declared proved in
C598. In particular, assemble the independent *ordered* reference for
alias edges, not just the membership iff: split physical positions at
the call ordinal and erase the suffix from the alias scan. Then obtain
all field equalities together, restating exact raw addresses and empty
pre-steps on the same lowered prefix. S3 integrates source-proved
`typedDecl`/`typedWhere`; neither assignment to actual demand
instances, K2, nor general parser refinement comes from the reservation
arithmetic. Do not reinterpret absence of a prefix as a K2 diagnosis.

## C supplement

Exact full interval order was proved in C, resolving the ordered-alias component noted above. The next step is to assemble the separate verified conditions of the unchanged frozen S2 proposition. The projection control is intentional: an irrelevant same-width body edit can have exactly the same ordinary certificate; this certificate does not attest the full original file on its own.

## D supplement

The two original corpus entries control-rose.yu and control-azure.yu instantiate the generic erasure theorem with all original-file premises. They share logical rows, edges and addresses, but their actual where-RHS and downstream call byte ranges differ. A complete older physical certificate is rejected.
