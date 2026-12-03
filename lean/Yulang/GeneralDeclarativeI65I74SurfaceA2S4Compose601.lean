import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Retraction601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Examples601

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (key listKey labelKey returned rhsType receiverType itemType
  RootRow NamedItemRow RecRhsRow)
open S1 S1.File596
open CommonNominalFullCarrier (nominal Equivalent Subtype subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_symm eqv_trans record_congr)
open GeneralNominalCenteredHeadMatCompilerSemantics (nominal_congr)

theorem unchanged_scoped_S4_correlated_scheme_holds :
    ScopedS4OriginalCorrelatedScheme601 := by
  intro b f q c original call
  obtain ⟨x,itemRead,itemExact⟩ := actual_call_supplies_its_item_without_selection original.2.1 call
  obtain ⟨p,rawRead,rawExact⟩ :=
    S2.unchanged_scoped_s2_ordinary_source_lowering_holds b f q c original call
  let s : Scheme := ⟨p,recRoster f,x⟩
  have recs : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r := fun _ _ => recRoster_iff_written_origin
  have decoded := (original_file_decoder_iff_actual_written_file b f).mpr original
  have result : lowerOriginal b q = some s := by
    unfold lowerOriginal
    rw [decoded]
    change (do
      let .call cc ← atStmt f q | none
      let pp ← S2.lowerOriginal b q
      let xx ← readItem f q cc.operand
      some (⟨pp,recRoster f,xx⟩ : Scheme)) = _
    rw [call]
    change (do
      let pp ← S2.lowerOriginal b q
      let xx ← readItem f q c.operand
      some (⟨pp,recRoster f,xx⟩ : Scheme)) = _
    rw [rawRead,itemRead]
    rfl
  exact ⟨s,result,⟨rawExact,recs,itemExact,
    regular_instantiation_models_every_original_raw_constraint original.2.1 rawExact recs itemExact,
    (fun _ m => retraction_preserves_the_entire_original_assignment_jointly rawExact recs itemExact m),
    (fun _ m => bottom_item_is_least_without_ordering_the_whole_receiver rawExact itemExact m),
    bottom_instantiation_reads_the_canonical_item rawExact⟩⟩

theorem actual_keep_inspect_and_named_all_have_the_same_kind_of_correlated_certificate :
    (∃ s, lowerOriginal Actual.keepsRec.text.toByteArray 11 = some s ∧
      ExactScheme Actual.keepsRec 11 Actual.keepCall s) ∧
    (∃ s, lowerOriginal Actual.inspectsRec.text.toByteArray 11 = some s ∧
      ExactScheme Actual.inspectsRec 11 Actual.recLabelCall s) ∧
    ∃ s, lowerOriginal Actual.positive.text.toByteArray 11 = some s ∧
      ExactScheme Actual.positive 11 Actual.seedCall s :=
  Examples.original_S4_goal_really_applies_to_all_three_actual_calls
    unchanged_scoped_S4_correlated_scheme_holds

private theorem raw_model_respects_joint_observational_equivalence
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {a m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) a) (same : JointSame a m) :
    GeneralDeclarativeHead320.Models (raw s) m := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro atom nope
    exact False.elim (List.not_mem_nil nope)
  · intro edge mem
    exact subtype_trans (same edge.1).1.2 (subtype_trans (fit.1.2 edge mem) (same edge.2).1.1)
  · intro e mem
    have proof := fit.2 e mem
    have shape := (actual_prefix_equation_iff pre).mp mem
    rcases shape with rfl | ⟨_,_,i,_,_,rfl⟩ | ⟨i,r,_,rfl⟩
    · change Equivalent (a (receiverType q)).1 (nominal listKey [.inl (a (itemType q)).1]) at proof
      change Equivalent (m (receiverType q)).1 (nominal listKey [.inl (m (itemType q)).1])
      exact eqv_trans (eqv_symm (same (receiverType q)).1)
        (eqv_trans proof (nominal_congr listKey (.cons (same (itemType q)).1 .nil)))
    · change Equivalent (m (itemType q)).1 (nominal (key i) [])
      exact eqv_trans (eqv_symm (same (itemType q)).1) proof
    · change Equivalent (a (rhsType i)).1
        (CommonNominalFullCarrier.record (labelKey r.field) (a (returned i)).1 .emptyRecord) at proof
      change Equivalent (m (rhsType i)).1
        (CommonNominalFullCarrier.record (labelKey r.field) (m (returned i)).1 .emptyRecord)
      exact eqv_trans (eqv_symm (same (rhsType i)).1) (eqv_trans proof
        (record_congr (labelKey r.field) (same (returned i)).1 (eqv_refl .emptyRecord)))

theorem the_whole_scheme_image_is_exact_with_no_residual_constraint
    {f : File} {q : Nat} {c : Call} {s : Scheme} (original : ExactScheme f q c s)
    (m : Assignment) :
    GeneralDeclarativeHead320.Models (raw s) m ↔ ∃ param, JointSame (instantiate s param) m := by
  constructor
  · intro fit
    exact ⟨m,original.retraction m fit⟩
  · rintro ⟨param,same⟩
    exact raw_model_respects_joint_observational_equivalence original.prefixExact (original.sound param) same

theorem certified_original_runner_represents_all_joint_instances
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (original : AuthoredFile b f) (call : CallAt f q c) {s : Scheme}
    (computed : lowerOriginal b q = some s) (m : Assignment) :
    GeneralDeclarativeHead320.Models (raw s) m ↔ ∃ param, JointSame (instantiate s param) m := by
  obtain ⟨other,got,cert⟩ := unchanged_scoped_S4_correlated_scheme_holds b f q c original call
  have eq := Option.some.inj (got.symm.trans computed)
  exact the_whole_scheme_image_is_exact_with_no_residual_constraint (eq ▸ cert) m

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
