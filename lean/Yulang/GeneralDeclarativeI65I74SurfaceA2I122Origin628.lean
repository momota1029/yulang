import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Forward628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

private theorem gate_false {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

set_option maxHeartbeats 4500000 in
theorem realized_projection_report_recovers_authored_source {f : Document} {q : Nat}
    {c : Claim} {w : Wire} (run : realize f q = some (c,w)) :
    q = f.consumerAt ∧ ∃ x, Authored f c x := by
  have replay := run
  unfold realize at replay
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at replay)
    | split at replay
    | obtain ⟨_,_,replay⟩ := replay)
  all_goals
    rename_i qGate prodRx seed tag prod consumerRx used cons bindGate seedPair enumGood tagGate
      i rootChoice rootDec d rootAt rootHead v head scope a childRole scopeWritten
      assoc o b member projWritten parentBody meth outName outTag outerWritten
      parentPair parentLookup rootGuards holderPair holderLookup assocHolder slot dt assocWritten
      memberGate j childChoice childDec leaf childAt childGate typeChoice choseType typeGate
      methodChoice choseMethod namedGround named readNamed solved solveRelease
      readGround actual afterRead k nextChoice nextDec nextImpl nextAt nextPair nextLookup nextGates
      nextBody choseNext
    have qOk := bne_eq_false_iff_eq.mp (gate_false qGate)
    obtain ⟨bindEq,diff⟩ : used = f.producer.binding ∧ used ≠ f.consumer.binding := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using gate_false bindGate
    have tagEq : tag = seedPair.2 := bne_eq_false_iff_eq.mp (gate_false tagGate)
    obtain ⟨input,ownerBinder,outSignature,retSig,outerName,noDefault,only⟩ :
        a = v ∧ b = v ∧ parentPair.2.assoc = some (o,none) ∧
         parentPair.2.returns = o ∧ meth = parentPair.2.method ∧
         parentPair.2.defaultBody = none ∧ projectionsOnlyAt f i = true := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,Bool.not_eq_false',and_assoc]
        using gate_false rootGuards
    have slotEq : slot = member := bne_eq_false_iff_eq.mp (gate_false memberGate)
    have roleAssoc : holderPair.2.assoc = some (member,dt) := slotEq ▸ assocWritten
    have scopeNone : leaf.scope = none := by simpa using gate_false childGate
    have attached : (typeChoice.nominal,typeChoice.tag) = (outName,outTag) :=
      bne_eq_false_iff_eq.mp (gate_false typeGate)
    obtain ⟨noScope,noOut,noAssoc⟩ :
        nextImpl.scope = none ∧ nextImpl.assoc = none ∧ nextPair.2.assoc = none := by
      simpa [Bool.or_eq_false_iff,and_assoc] using gate_false nextGates
    rw [tagEq] at prod
    rw [bindEq] at cons diff
    rw [input] at scopeWritten
    rw [ownerBinder] at projWritten
    rw [outerName,← (Prod.mk.inj attached).1,← (Prod.mk.inj attached).2] at outerWritten
    let x : Originals :=
      ⟨seed,seedPair.2,seedPair.1,d,parentPair.2,parentPair.1,v,childRole,o,member,
        leaf,holderPair.2,holderPair.1,typeChoice,methodChoice,nextImpl,nextPair.2,nextPair.1,nextBody⟩
    refine ⟨qOk,x,?_⟩
    exact ⟨rfl,qOk,prod,cons,diff,(enum_lookup_iff _ _ _ _).mp enumGood,
      (selected_iff _ _ _).mp rootChoice,rootAt,(role_lookup_iff _ _ _ _).mp parentLookup,
      head,scopeWritten,projWritten,outSignature,retSig,noDefault,outerWritten,
      (projection_scope_iff _ _).mp only,(role_lookup_iff _ _ _ _).mp holderLookup,
      ⟨dt,roleAssoc⟩,(selected_iff _ _ _).mp childChoice,childAt,scopeNone,
      (completed_type_is_written_choice roleAssoc).mp choseType,
      (completed_method_is_written_choice _ _ _ _ _ _).mp choseMethod,
      (selected_iff _ _ _).mp nextChoice,nextAt,(role_lookup_iff _ _ _ _).mp nextLookup,
      noAssoc,noScope,noOut,(completed_method_is_written_choice _ _ _ _ _ _).mp choseNext⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
