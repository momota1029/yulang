# C685 focused verification

C684 baseline e06f4c3ee621c01d346afffe98106285fbea2b39. Integration 55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1; final instructions byte-identical to the initial pin.
- notes/plan/dots-standing-orders.md: 0f40b5deed9f1b398384c57bfd667ec4ca21bdbb
- notes/plan/dots-inbox.md: 60f0ce5dea7a0040eab89713a45510101e0c282c

Toolchain: official Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Focused command: `lean -j 1 --trust=0 -DwarningAsError=true --root=<source> [-o <object>] <file>`.
Work and replay used separate new object directories over the previously verified dependency layers. All new Lean sources were read back by SHA and elaborated; logs of the replay audit modules and the combined import matched byte for byte.
No whole Lake build, verify-lean.sh, hosted CI or Rust.

- Phase 1: ba8eb5fc3769d0d7924d59c83d606cfb917cebb6
- Phase 2: 59423396b0131898fa71e3ad1469eccaaec3f389
- Phase 3: 441215d9fab9f99f8b8af6b973f23f093901bfc1
- Phase 4: 4d3501ea91933fc05a966131378de0c4ec0e5b5f
- Phase 5: 554763c595ef5b0d346ca2a4d69e90377e4ac804
- Phase 6: feba6bd84ebaeb96fadbc9a236bf82e81954895c
- Phase 7: df5016fd56798a6f6e3af904a0d1d99a864d0536
- Phase 8: c25adfe578a67f80b60cdb5f1e9b481de8140f91
- Phase 9: dffc43a754ab3e318b53f484d232f79841de9f39
- Phase 10: 2d0c93fae7f98679389e4d932ecaaf6e4f2054c1
- Phase 11: 67945faf171265caaf61ca28c232ac2bba995452
- Phase 12: 4b8b795e919e9e25d270b128c0b48fc4d366925e
- Phase 13: 05a761b71d794b1708e68a2aec3ab573c36bc591
- Aggregates: fd7acdc3b49a0aa96287b2f678142d9fae56691a (old text prefix preserved).

Accepted audit files (name, axiom queries, independent exit):
~~~text
RankOne          9 0
Correlated      13 0
Boundary        11 0
Actual          11 0
Used             9 0
Self            11 0
Structured       7 0
Result          13 0
Rows            14 0
Closed          23 0
Handler         12 0
Runtime         12 0
Preservation     5 0
~~~

The additional standalone tests Boxed (124), StrongArg (124), StrongReverse (124), Packed (124), StrongRigid (124), ReversePacked (124), Duplicate (124), DepBox (124), RigidBox (124), Meet (124) were scratch attempts and are not published as proofs (124: timeout). The kernel-checked closed-term decision controls and exact semantic handler theorem are independent of these attempts. The runtime matrix counts (recovered, still pending, prior settled preserved): (112, 28, 24).

Combined strict import output, followed by runtime exit/matrix and focus exit:
~~~text
'Yulang.I143.C685.CorrelatedTransfer.subtype_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.RankOne.old_transfer_false' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C685.Unattained.no_single_assignment' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C685.TermBoundary.no_closed_term' depends on axioms: [propext, Quot.sound]
'Yulang.I143.C685.RowWidth.sharp_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.ClosedCompare.exact_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.HandlerExact.least_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.HandlerAudit.exact_old_ast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.HandlerRowBudget.counted_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.HandlerPoleBarrier.no_closed_argument_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.I143.C685.Preservation.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Yulang.I143.C685.Preservation.pending_same_models' depends on axioms: [propext, Classical.choice, Quot.sound]
0
(112, 28, 24)
0
~~~
