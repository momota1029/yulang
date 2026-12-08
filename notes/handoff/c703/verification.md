# C703 independent verification

Final code/document pin: 2094cf5d53f5e2986b6d16513dc9a20f6acacff0. Previous terminal: 43159730cc05fa2db26ec9464b8255ec4ee6ec10. Integration read: 0357a1b67e5c251fa2c297c621f23dc62052281f.

Lean 4.35.0 / eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Every new module: focused compilation with -j 1 --trust=0 -DwarningAsError=true; every listed audit and both consumers used the same flags. Exit 0 on independent published-source replay. No whole Lake/verify scripts. Existing prerequisites were reused.

## Published stages
- A 89f5f95e5570af539aee8e16b769d40f487a90e6 — 4 proof modules, 1 checked audit files; 7 exact pinned files.
- B 55edca0bc523d3788c0b2ea12403f5ef638c908b — 5 proof modules, 1 checked audit files; 7 exact pinned files.
- C 13c071161fbdb048bea88047863a6e1573195869 — 2 proof modules, 1 checked audit files; 4 exact pinned files.
- D f4670999739ffdcdb7c09d29bb61ea7c69c494a1 — 3 proof modules, 1 checked audit files; 6 exact pinned files.
- E 3747c58b542a2ef65f97270d9ae3bb56bf47cf88 — 2 proof modules, 1 checked audit files; 5 exact pinned files.
- F 8978f1cc51580ba7a427ea4ce70b0f7f8a0c9ed0 — 4 proof modules, 1 checked audit files; 7 exact pinned files.
- G a34569d46907d855bfcd40cfb6211e566e1bcdad — 6 proof modules, 1 checked audit files; 8 exact pinned files.
- H f957f5e5ab55149e357cc9d0602f3c9297282ca2 — 7 proof modules, 1 checked audit files; 10 exact pinned files.
- I b0e95cf2c703353df9a19cc554c1dc164e9bff8f — 2 proof modules, 1 checked audit files; 4 exact pinned files.
- J 2b3fb54ff9f9d923c6f2bec582921a5a19554b2a — 4 proof modules, 1 checked audit files; 7 exact pinned files.
- K 67cea0bf0254ecc1ea3c85ec374edbe78503101a — 1 proof modules, 1 checked audit files; 3 exact pinned files.
- L 2094cf5d53f5e2986b6d16513dc9a20f6acacff0 — 2 proof modules, 2 checked audit files; 6 exact pinned files.

## Strict axiom answers
- lean/Audit/I146C703Lexical.lean: 12.
- lean/Audit/I146C703UseTree.lean: 13.
- lean/Audit/I146C703SourceScope.lean: 5.
- lean/Audit/I146C703FamilyReader.lean: 10.
- lean/Audit/I146C703ProgramReader.lean: 9.
- lean/Audit/I146C703PerPortRows.lean: 9.
- lean/Audit/I146C703MixedCallback.lean: 15.
- lean/Audit/I146C703FixedData.lean: 16.
- lean/Audit/I146C703Boundary.lean: 8.
- lean/Audit/I146C703FusedReadback.lean: 14.
- lean/Audit/I146C703FusedScope.lean: 4.
- lean/Audit/I146C703ResumePilot.lean: 12.
- lean/AuditI146C699A.lean: 25.

Allowed axioms only: Classical.choice, Quot.sound, propext. The six axiom queries from the relevant supervisor negative excerpt, replayed separately, are not included in the 152 count.
The repaired C699 file used the original guards; all 10 guard checks passed.

## Independent controls
- All 42 new root imports in publication order, with 15 kernel regression statements and additional declaration checks.
- The old captured lexical record keeps (0,9); the explicit annotation checks; a denied annotation is absent.
- The three-call source uses declaration identities 71, 72, 71 at one centre, with no common argument head; the fused display is present. An external raw request also reaches the shared checker.
- Actual pilot results: send, annotated callback, one/field/branchPair/recordChoice produce one result each; badCallee is independently rejected. both/echo/strip/strip2, polyId, the old captured-record and the old escape are outside the pilot guard.
- Relevant excerpt of supervisor C702 Negative.lean at 0357a1b67e5c251fa2c297c621f23dc62052281f (blob 57a3ce301990f7a0fcd5946e546a2a7939d00c28) replays; four additional pilot checks reject unusedBadClosure and illTypedBranch, and preserve residuals for the monomorphic counterexamples. No older permissive readers are consulted on misses. The unmodified full external file fails strict elaboration at the unrelated positiveAndSignedEmitUntypableInstance theorem (unresolved arity, and after a local arity annotation the proof's target still mismatches). The excerpt leaves out only that auxiliary block; the supervisor's repository file was not changed.

63 final sources/notes matched the independent workspace by exact blob. Changed existing paths: lean/AuditI146C699A.lean, lean/Yulang.lean, notes/heartbeat/dots-main.md. No new proof placeholders or nonstandard axioms.
