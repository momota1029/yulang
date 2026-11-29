import Yulang.GeneralDeclarativeI65I74BackedTailMask495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent exactEmpty Subtype)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep
  producerEq_iff_probe producerLe_iff_probe)
open GeneralDeclarativeRecordReconstruct330 (isField)
open GeneralDeclarativeRecordSpine330 (Spine was_named)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_symm eqv_trans record_congr eqv_refl)
open GeneralDeclarativeEndpointRecord336 (mask_equiv)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open Checker408 (Problem)

theorem exact_terminal_has_width_nonfield_profile495 (hidden : List Nat) :
    HasWidthNonFieldProfile495 hidden exactEmpty := by
  intro depth rank env obs off
  cases rank <;> cases obs <;> simp_all [isField,mask,exactEmpty,observeTy,
    CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep]

/-- A required field is absent in the exact empty record, but an
optional payload test can use the *known* absence. Outer masking
retains the width observation, not this test at the hidden label. -/
theorem outer_mask_is_not_exact_empty_at_hidden_label495 (hidden : List Nat) (label : Nat)
    (member : label ∈ hidden) :
    ¬ Subtype (mask hidden exactEmpty) exactEmpty := by
  intro below
  let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have before : ProbeAt Common.rowLe 0 env (observeTy 1 exactEmpty) (.optional label (.base .int)) := by
    change label ∉ ([] : List Nat) ∨ (CommonNominalFinite.Observation.base .int :
      CommonNominalFullDemand.Observation Row) = .trivial
    exact .inl (by simp)
  have after := (producerLe_iff_probe _ _).mp (below 1) 0 env (.optional label (.base .int)) before
  change label ∉ hidden ∨ (CommonNominalFinite.Observation.base .int :
    CommonNominalFullDemand.Observation Row) = .trivial at after
  simp [member] at after

theorem masked_parent_does_not_equal_the_raw_exact_terminal495 (label : Nat) (field : Ty) :
    ¬ Equivalent (mask [label] (record label field exactEmpty)) exactEmpty := by
  have cancellation := (mask_hidden_prefix_cancels_iff495 [label] label field exactEmpty (by simp)).mpr
    (exact_terminal_has_width_nonfield_profile495 [label])
  intro proposed
  exact outer_mask_is_not_exact_empty_at_hidden_label495 [label] label (by simp)
    (eqv_trans (eqv_symm cancellation) proposed).1

/-- Source support can justify the actual exact-empty lower value,
without turning the carrier mask into that named value. -/
theorem actual_backed_exact_end_does_not_equal_parent_mask495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode}
    (original : a.atMode p mode)
    {completed : Nat → Prop} (support : Supported p.state.core.current.ordinary completed)
    (stored : Spine (restriction support) (byMode a.tail mode) [] (.primitive .exactEmpty []))
    (m : I72.Model) (fit : Fits p.state m) :
    ¬ Equivalent (mask [a.label] (m.assignment (byMode a.root mode)).1)
      (m.assignment (byMode a.tail mode)).1 := by
  have known := GeneralDeclarativeEqualities322.entails (was_named stored) m.assignment fit.1.1
  change Equivalent (m.assignment (byMode a.tail mode)).1 exactEmpty at known
  have root := fit.1.1.2 _ original.2.1
  have int := fit.1.1.2 _ original.2.2
  change Equivalent (m.assignment (byMode a.root mode)).1
    (record a.label (m.assignment (byMode a.field mode)).1 (m.assignment (byMode a.tail mode)).1) at root
  change Equivalent (m.assignment (byMode a.field mode)).1 (.base .int) at int
  have folded := mask_equiv [a.label] (eqv_trans root (record_congr _ int known))
  intro earlier
  exact masked_parent_does_not_equal_the_raw_exact_terminal495 a.label (.base .int)
    (eqv_trans (eqv_symm folded) (eqv_trans earlier known))

def exactSpineValue495 : List (Nat × Ty) → Ty
  | [] => exactEmpty
  | (k,v)::tail => record k v (exactSpineValue495 tail)

def finiteExactSpine495 : List (Nat × CommonNominalFullDemand.Ty Row) → CommonNominalFullDemand.Ty Row
  | [] => .exactEmpty
  | (k,v)::tail => .record k v (finiteExactSpine495 tail)

private theorem observe_exact_spine495 (fs : List (Nat × Ty)) (depth : Nat) :
    observeTy depth (exactSpineValue495 fs) =
      finiteExactSpine495 (fs.map fun row => (row.1,nodeAt495 depth row.2)) := by
  induction fs with
  | nil => rfl
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    change CommonNominalFinite.Ty.record k (nodeAt495 depth v)
      (observeTy depth (exactSpineValue495 tl)) = _
    rw [ih]
    rfl

private theorem finite_exact_spine_required495 (hidden : List Nat)
    (fs : List (Nat × CommonNominalFullDemand.Ty Row)) (key : Nat)
    (env : Environment Row) (ord : CommonNominalFullDemand.Ty Row → CommonNominalFullDemand.Ty Row → Prop) :
    MaskedProbeStep Common.rowLe env ord hidden (finiteExactSpine495 fs) (.field key .trivial) ↔
      key ∈ fs.map Prod.fst ∧ key ∉ hidden := by
  induction fs with
  | nil => simp [finiteExactSpine495,MaskedProbeStep]
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    by_cases eq : key = k
    · subst key
      by_cases has : k ∈ hidden
      · simp [finiteExactSpine495,MaskedProbeStep,has,ih]
      · simp [finiteExactSpine495,MaskedProbeStep,has,CommonNominalFullDemand.maskedProbeStep_trivial]
    · simp [finiteExactSpine495,MaskedProbeStep,eq,ih]

private theorem finite_hidden_exact_spine_blocks_optional495 (hidden : List Nat)
    (fs : List (Nat × CommonNominalFullDemand.Ty Row)) (key : Nat) (inMask : key ∈ hidden)
    (env : Environment Row) (ord : CommonNominalFullDemand.Ty Row → CommonNominalFullDemand.Ty Row → Prop) :
    ¬ MaskedProbeStep Common.rowLe env ord hidden (finiteExactSpine495 fs) (.optional key (.base .int)) := by
  induction fs with
  | nil => simp [finiteExactSpine495,MaskedProbeStep,inMask]
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    have block : ¬ (key = k ∧ k ∉ hidden) := by
      rintro ⟨rfl,no⟩
      exact no inMask
    simpa [finiteExactSpine495,MaskedProbeStep,block] using ih

private theorem finite_unwritten_exact_field_allows_optional495
    (fs : List (Nat × CommonNominalFullDemand.Ty Row)) {key : Nat} (no : key ∉ fs.map Prod.fst)
    (env : Environment Row) (ord : CommonNominalFullDemand.Ty Row → CommonNominalFullDemand.Ty Row → Prop) :
    MaskedProbeStep Common.rowLe env ord [] (finiteExactSpine495 fs) (.optional key (.base .int)) := by
  induction fs with
  | nil => simp [finiteExactSpine495,MaskedProbeStep]
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    have different : key ≠ k := fun h => no (List.mem_cons.mpr (.inl h))
    have noTail : key ∉ tl.map Prod.fst := fun arg => no (List.mem_cons_of_mem _ arg)
    simpa [finiteExactSpine495,MaskedProbeStep,different] using ih noTail

/-- If the hidden label is actually written, a required probe separates
the two sides. If it is not, the raw exact terminator permits a
nontrivial optional probe which the mask does not. These are different
positive observations, not tests for absence of implemented clauses. -/
theorem outer_mask_never_equals_exact_spine_at_hidden_label495
    (hidden : List Nat) (fs : List (Nat × Ty)) (label : Nat) (inMask : label ∈ hidden) :
    ¬ Equivalent (mask hidden (exactSpineValue495 fs)) (exactSpineValue495 fs) := by
  intro equal
  let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
  let rows := fs.map fun row => (row.1,nodeAt495 1 row.2)
  have labels : rows.map Prod.fst = fs.map Prod.fst := by simp [rows,List.map_map,Function.comp_def]
  have both := (producerEq_iff_probe _ _).mp ⟨equal.1 1,equal.2 1⟩ 0 env
  have acts (o) : MaskedProbeStep Common.rowLe env (fun _ _ => True) hidden
        (finiteExactSpine495 rows) o ↔
      MaskedProbeStep Common.rowLe env (fun _ _ => True) [] (finiteExactSpine495 rows) o := by
    have obs := both o
    change ProbeAt Common.rowLe 0 env (CommonNominalFinite.Ty.mask hidden (observeTy 1 (exactSpineValue495 fs))) o ↔
      ProbeAt Common.rowLe 0 env (observeTy 1 (exactSpineValue495 fs)) o at obs
    rw [observe_exact_spine495] at obs
    simpa only [ProbeAt,ProbeStep,CommonNominalFullDemand.maskedProbeStep_mask,List.nil_append] using obs
  by_cases written : label ∈ fs.map Prod.fst
  · have visible := (finite_exact_spine_required495 [] rows label env (fun _ _ => True)).mpr
      ⟨by simpa [labels] using written,by simp⟩
    have hiddenResult := (acts (.field label .trivial)).mpr visible
    exact ((finite_exact_spine_required495 hidden rows label env _).mp hiddenResult).2 inMask
  · have bare := finite_unwritten_exact_field_allows_optional495 rows
      (show label ∉ rows.map Prod.fst by simpa [labels] using written) env (fun _ _ => True)
    exact finite_hidden_exact_spine_blocks_optional495 hidden rows label inMask env _
      ((acts (.optional label (.base .int))).mpr bare)

theorem exact_spine_has_width_nonfield_profile495 (hidden : List Nat) (fs : List (Nat × Ty)) :
    HasWidthNonFieldProfile495 hidden (exactSpineValue495 fs) := by
  intro depth rank env obs off
  cases fs with
  | nil => exact exact_terminal_has_width_nonfield_profile495 hidden depth rank env obs off
  | cons entry tl =>
    rcases entry with ⟨k,v⟩
    cases rank <;> cases obs <;> simp_all [isField,exactSpineValue495,record,mask,observeTy,
      CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep]

theorem masked_parent_never_equals_the_raw_exact_spine495
    (label : Nat) (field : Ty) (fs : List (Nat × Ty)) :
    ¬ Equivalent (mask [label] (record label field (exactSpineValue495 fs))) (exactSpineValue495 fs) := by
  have cancel := (mask_hidden_prefix_cancels_iff495 [label] label field _ (by simp)).mpr
    (exact_spine_has_width_nonfield_profile495 [label] fs)
  intro same
  exact outer_mask_never_equals_exact_spine_at_hidden_label495 [label] fs label (by simp)
    (eqv_trans (eqv_symm cancel) same)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
