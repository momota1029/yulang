# C683 focused verification

Integration: 55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1.
Baseline: 35fdb3b4d793fd2029023d0513aa8ce632326eea.
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), -j 1 --trust=0 -DwarningAsError=true.
Recompiled the added source bytes at their published commits against the previous focused dependency layer; newly run outputs compared byte for byte to the original strict logs. The three aggregate files were only appended; the focused combined import test loads all new source modules, not all historical Lean.

- Phase 1: 8fbddbfcf9d508fce469d8cac23e1a0c0c771158 (2 Yulang modules, 4 standalone audit files)
- Phase 2: b11be47e5c7849cfa9bad16f05b1da1d44e71975 (9 Yulang modules, 4 standalone audit files)
- Phase 3: 8be6c46983376367b9510354cdec0118c1ff5324 (11 Yulang modules, 4 standalone audit files)
- Phase 4: 0f0821eda2665776f11df7486bd4630279543bd8 (12 Yulang modules, 3 standalone audit files)
- Phase 5: f5f2ccf517145c070bce7be176ff80aaa489c219 (5 Yulang modules, 11 standalone audit files)
- Phase 6: b4e8774eca026b888135e454740cd2608ef4b388 (7 Yulang modules, 6 standalone audit files)
- Phase 7: 75cd211b3cd082ab9bcc91875e8077849784d6ea (1 Yulang modules, 4 standalone audit files)
- Phase 8: 2b6042bb2c7f35da748d04a8c92ea077b75067d7 (0 Yulang modules, 2 standalone audit files)

## Independent audit exit statuses

~~~text
Rewrite 0
ExactEmpty 0
SameLabel 0
Product 0
SpineShape 0
SpineMissing 0
SpinePresent 0
Layered 0
WidthShape 0
WidthPlain 0
WidthDefaulted 0
Aligned 0
Layouts 0
StillIncomplete 0
Lattice 0
Compatible 0
LayoutWidth 0
LayoutPermute 0
LayoutFrames 0
LatticeBoundary 0
LatticeCrossing 0
LatticeOverlap 0
LatticeEmptyOverlap 0
LatticeMixedMeet 0
LatticeArrowMeet 0
Barriers 0
Endpoints 0
Repair 0
CompatibleOneSided 0
CompatiblePresent 0
CompatibleReverse 0
CompatibleBoundary 0
Integrated 0
Profiles 0
RepairLeftOnly 0
RepairLeftExtra 0
RepairRightExtra 0
RepairBoundary 0
Focused 0
~~~

166 local #print axioms checks used only the permitted set. Runtime result for independent four-operation regression matrix (recovered, still deferred, previously settled unchanged): (12, 12, 12). These are guards, not kernel completeness claims.

## Focused combined imports

~~~text
'Yulang.I143.C683.RepairResume.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C683.EndpointBounds.Expr.lower_exact' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C683.OptionalProfiles.inter_optional' depends on axioms: [propext, Quot.sound]
~~~

Whole Lean build, full verify-lean, hosted CI, and Rust were not run.
