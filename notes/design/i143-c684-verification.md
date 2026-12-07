# C684 focused verification

Integration: 55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1.
C683 baseline: a345e372475960ede0295e120a3f0f79dc2caef5.
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), official executable: `lean -j 1 --trust=0 -DwarningAsError=true --root=<src> [-o <object>] <source>`. No whole build, verify-lean, hosted CI, or Rust.

- Phase 1: d502bffdb6ee7cf3d48d956e1888a7821b0ca749
- Phase 2: e491c2ce3af362d62fa0c0fffd5ef17c3f1e36dc
- Phase 3: 2fe60fb022ed31a55ed7d4f437d59cd7e3eb3c23
- Phase 4: 93cdfffde2445df8493a593f2a8ee28bc613e031
- Phase 5: 9791425500b61bbcf827e19bb3aeda4f760b8c79
- Phase 6: 46af9bdd0ba71fb44e4ecffce60b9c011e2417f1
- Phase 7: 3cb95f5c441e4e7dd051f87f4c2ed79f8fe75451
- Phase 8: b7bc8f298b560b7bde436effc6c0831d932d11df
- Phase 9: a7a8579067b3232ee49628916c6760448899f2f5
- Phase 10: 2cdc08c8a4899ce7c7e4287245ee3232d3c35860
- Phase 11: d3e68db24a716b4750e90b97e89b8ea0179472bd
- Phase 12: 99d295d7d42ff37c0961b53742d563161e009a4d
- Aggregates (append-only): b7bea36176cc988875d225ce7b2ab33da8fb64b1

Every added Yulang module was recompiled against the previous verified dependency layer using the fixed Git blob bytes in a separate object directory. New audit checks were elaborated in a strict local run. Independent successes below have output compared with the original log. 124 means timeout; 137 means the process was killed; pending means no terminal independent result inserted at reporting time. None are interpreted as a proof failure or a verification pass. The `OpenAbsent` proof, after an initial killed process, also completed locally and is published as an individual audit. The runtime check is separate.

## Independent audit status (local axiom queries, independent exit)

~~~text
Split                  13  0
Optional               10  0
SplitOriginal           2  0
SplitReverse            2  0
Universal              11  0
SplitDisjoint           2  0
SplitNested             2  0
OptionalOriginal        2  0
OptionalReverse         2  0
OptionalDisjoint        2  0
OptionalNested          2  0
DualLaws               12  0
Dual                    7  0
UpperOriginal           2  0
UpperSwapped            2  0
UpperPacked             2  0
UpperRigid              2  0
Lazy                    5  0
Mixed                   6  0
Compact                 4  0
DualUnrelated           2  0
DualPromote             2  137
DualReverse             2  137
DualNested              2  137
Open                    8  0
Preservation            3  0
DualBoundary            2  124
LazyIgnored             2  124
LazyRepeated            2  0
Directional             7  0
MixedMissing            2  124
MixedSwapped            2  124
OpenReversed            2  124
LateTheory              9  0
OpenBoundary            2  pending
OpenTwice               2  124
MixedPromote            2  124
LazyBoundary            2  pending
ScalarGap               4  0
DirectionalDomain       2  137
DirectionalReverse      2  0
DirectionalMeet         2  0
DirectionalBoundary     2  0
OpenAbsent              2  pending
~~~

Both combined imports exit 0 and output matches:

~~~text
'Yulang.I143.C684.SplitResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.OptionalResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.UniversalResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.UpperResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.DualResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.LazyResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.MixedResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.OpenResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.DirectionalResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.ConflictTag.no_shared_tag_envelope' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C684.ConflictRankZero.testing_bottom_result' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C684.ConflictRankZero.rank_zero_transfer' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C684.CompactWidth.existing_push_no_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C684.ScalarProbeGap.lower_not_attained' depends on axioms: [propext, Quot.sound]
~~~

Runtime-only portably reproduced matrix (recovered, still pending, prior settled preserved): (32, 16, 12).
