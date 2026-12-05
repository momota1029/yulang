# Focused C649 replay

This is a focused Lean proof/audit, not the whole Lake build or a Rust
compiler run. Use Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
For each step the compiler flags are `-j 1 --trust=0 -DwarningAsError=true`.
Start from the pinned integration head recorded in the handoff and
the unchanged older proof dependencies furnished by the C648 snapshot.
Use a fresh output tree for all I-131 modules; do not reuse C648/C649
objects when replaying from published sources.

From the repository's `lean` directory, resolve the earlier proof
dependencies on `LEAN_PATH` and compile these I-131 modules in order
(all names begin with `Yulang.GeneralDeclarativeI65I74SurfaceA2I131`):

1. Loader648, Pilot648, Goal648, Windows648, Alignment648, Frames648,
   ArgFrames648, RoleFrames648, UseFrames648, WhereFrames648.
2. SeparatorCount649, Seat649, CanonicalBlocks649, RoleForward649,
   UpperFrames649, Forward649.
3. Compile `Audit.I131C648SourceInstances`; run
   `Audit/I131C649Proof.lean` under the strict flags. Check that the frozen
   theorem has only the three standard axioms, and that the full
   declaration audit reports both inherited and new modules.

Run the execution controls with the same flags plus `--run`. Supply
the path to the original `notes/design/i131-c648/fixtures` directory to
`Audit/I131C648Runtime.lean`, `Audit/I131C648SourceInstances.lean`,
`Audit/I131C648LayoutStress.lean` and `Audit/I131C649UpperUse.lean`.
`Audit/I131C649SeparatorControls.lean` has no fixture argument. Check the
exit status rather than inferring a pass from any partial output.

## Exact original-file certificate

The application suite in the audit directory does not use a trusted
native computation or posit a prepared pack. It first proves symbolically
that a canonical UTF-8 block partition yields each original byte window.
It then supplies explicit block coordinates for the existing six literal
files and proves that all of them are precisely the archived source
bundle. It proves direct loads as the declarative entry relation
(including the actual lexical prefix decisions), and proves the two
packs by the declarative scope projection. The unchanged authored
prelude proof supplies the static decoding conjunct. This avoids
partial reduction of the entire decoder/loader.

After step 3 compile `Audit.I131C649LiteralLayout`,
`Audit.I131C649LiteralFiles`, `Audit.I131C649LiteralLoads`,
`Audit.I131C649LiteralPack`, and `Audit.I131C649LiteralApply`, in this
order. Run `Audit/I131C649LiteralAxioms.lean` under the strict flags.
Two independently authored source bundles, including the K2-producing
one, instantiate the complete theorem without a preparation or
byte-emission premise. For the positive bundle, any different ordinal
at the same file is formally rejected. Re-execute
`Audit/I131C648SourceInstances.lean` to confirm the external files
are the archived literals and to observe the particular selection and
K2 outcomes. The existence proof itself does not claim to reduce or
identify those particular runtime wires in the kernel.
