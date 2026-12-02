import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotGoal581
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579

/-! The complete C581 premises are jointly inhabited on the actual
seed program. The definition is only used as a hypothesis in this
file; its proof is not supplied in the freeze cycle. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open SurfaceA1Goal570.Positive

theorem actual_seed_has_all_snapshot_premises :
    SyntaxScope seedFile ∧ CallAt seedFile 10 seedCall ∧
      Original seedFile 10 seedCall seedReceipt ∧
      seedCall.item.value = .variant "seed" "one" :=
  ⟨seed_scope, seed_call, seed_receipt_is_written, rfl⟩

/-- Apply the entire frozen goal with the actual file and all
premises, not only the separately certified static catalogue. The
returned list is nonempty and the item is at its written physical
slot and enum owner (not the stone declaration or the recursive RHS). -/
theorem actual_seed_applies_the_entire_frozen_snapshot_goal
    (goal : SurfaceSourceTypedSnapshotGoal581) :
    ∃ (look : Classifier) (t : Tape) (p : TypedPrefix) (s : Stage) (xs : List Receipt) (r : EnumRead),
      (∀ f k cl, look f k = some cl ↔ WrittenTypeClass f k cl) ∧
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ ExactPrefix seedFile 10 seedCall t p ∧
      Lower578.lower t = some s ∧ ExactStage seedFile 10 seedCall p s ∧
      atStages p s = some xs ∧ seedReceipt ∈ xs ∧ readEnumOperand p = some r ∧
      TypedWhereLink look seedFile 10 seedCall p seedReceipt r "seed" "one" ∧
      r.enumSource = 0 ∧ r.slot = 43 ∧
      look seedFile listKey = some .standardList ∧
      look seedFile (key 0) = some (.writtenNullaryEnum 0 "seed" "one") := by
  obtain ⟨look,correct,run⟩ := goal
  obtain ⟨sc,call,source,item⟩ := actual_seed_has_all_snapshot_premises
  obtain ⟨t,p,s,xs,r,emit,ht,lp,ep,ls,es,receipts,member,read,typed⟩ :=
    run seedFile 10 seedCall seedReceipt "seed" "one" sc call source item
  have owner : r.enumSource = 0 := by
    have side := typed.sourceItem
    change "seed" = "seed" ∧ "one" = "one" ∧
      EnumAt seedFile r.enumSource "seed" "one" ∧
      SourceItem seedFile seedCall.item.value (.inl r.enumSource) at side
    have owners := side.2.2.2
    change (Sum.inl r.enumSource : Nat ⊕ Nat) ∈ [Sum.inl 0] at owners
    exact Sum.inl.inj (List.mem_singleton.mp owners)
  refine ⟨look,t,p,s,xs,r,correct,emit,ht,lp,ep,ls,es,receipts,member,read,typed,owner,
    typed.sameSlot.2,?_,?_⟩
  · exact (correct _ _ _).mpr .list
  · have old := typed.enumType
    rw [typed.enumConstructor,owner] at old
    exact old

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
