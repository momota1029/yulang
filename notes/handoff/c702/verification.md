# C702 independent verification

Code pin: `c2058b335ce9a4cf66c7ca0a1d2390fb982bb454`. Compared against C701's terminal pin `0944056f1501b088220a74838423e40a4cc12d08`.
Only the two existing paths `lean/Yulang.lean` (append-only) and `notes/heartbeat/dots-main.md` changed.

Lean 4.35.0, x86_64-unknown-linux-gnu, release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Focused commands: `lean -j 1 --trust=0 -DwarningAsError=true -o …` in dependency order; `lean -j 1 --trust=0 -DwarningAsError=true` for each audit and combined focused consumer. Exit 0 on the working and independent scopes for each published proof module and audit; exit 0 on combined consumer in independent replay. Existing prerequisites were reused. Whole Lake/verify scripts intentionally not run.

## Audit answers

- `lean/Audit/I146C702Chain.lean`: 11.
- `lean/Audit/I146C702Compound.lean`: 9.
- `lean/Audit/I146C702Core.lean`: 14.
- `lean/Audit/I146C702Cross.lean`: 4.
- `lean/Audit/I146C702Escape.lean`: 14.
- `lean/Audit/I146C702Models.lean`: 16.
- `lean/Audit/I146C702Readback.lean`: 7.
- `lean/Audit/I146C702Records.lean`: 12.
- `lean/Audit/I146C702Rename.lean`: 5.
- `lean/Audit/I146C702Scope.lean`: 4.
- `lean/Audit/I146C702UseTrees.lean`: 13.
- `lean/Audit/I146C702Width.lean`: 12.

Only `Classical.choice`, `Quot.sound`, `propext` (121 queries). The new module sources contain no `sorry`, `admit`, `native_decide`, or new axiom.

## Independent consumer observations

- Compound formerly deferred three-call guard: actual checked readback is present.
- Captured Boolean condition in a saved closure: actual checked readback is present.
- An earlier saved polymorphic identity used inside the record closure: actual visitor retained zero needs and next slot 9; actual checked readback is present. No all-results theorem is asserted for this last cross-control.

55 final code/document blobs matched the independent workspace byte-for-byte. Each stage was refetched by commit SHA, and its changed paths and fetched content were checked against the expected tree. All new source/config blobs and checked-in notes were independently hashed. The root import order was tested for all 37 additions together.
