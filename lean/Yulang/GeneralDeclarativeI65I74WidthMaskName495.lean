import Yulang.GeneralDeclarativeI65I74OuterMaskProfile495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent)
open CommonNominalFullDemand (Observation Environment ProbeAt ProbeStep MaskedProbeStep
  ProducerEq producerEq_iff_probe)
open GeneralDeclarativeRecordReconstruct330 (isField)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans eqv_symm)

def widthSpineValue495 : List (Nat × Ty) → Ty
  | [] => .emptyRecord
  | (k,v)::tl => record k v (widthSpineValue495 tl)

def finiteWidthSpine495 : List (Nat × CommonNominalFullDemand.Ty Row) → CommonNominalFullDemand.Ty Row
  | [] => .emptyRecord
  | (k,v)::tl => .record k v (finiteWidthSpine495 tl)

def nodeAt495 (depth : Nat) (t : Ty) : CommonNominalFullDemand.Ty Row :=
  CommonNominalSyntax.observe (CommonNominalSyntax.graph Row) depth (.node t)

theorem observe_width_spine495 (fields : List (Nat × Ty)) (depth : Nat) :
    observeTy depth (widthSpineValue495 fields) =
      finiteWidthSpine495 (fields.map fun row => (row.1,nodeAt495 depth row.2)) := by
  induction fields with
  | nil => rfl
  | cons r tl ih =>
    rcases r with ⟨k,v⟩
    change CommonNominalFinite.Ty.record k (nodeAt495 depth v)
       (observeTy depth (widthSpineValue495 tl)) = _
    rw [ih]
    rfl

def WidthMaskClean495 (hidden : List Nat) (fields : List (Nat × Ty)) : Prop :=
  ∀ k ∈ fields.map Prod.fst, k ∉ hidden

private theorem finite_width_mask_clean_probe495 (hidden : List Nat)
    (fs : List (Nat × CommonNominalFullDemand.Ty Row))
    (clean : ∀ k ∈ fs.map Prod.fst, k ∉ hidden)
    (env : Environment Row) (ord : CommonNominalFullDemand.Ty Row → CommonNominalFullDemand.Ty Row → Prop)
    (probe : Observation Row) :
    MaskedProbeStep Common.rowLe env ord hidden (finiteWidthSpine495 fs) probe ↔
      MaskedProbeStep Common.rowLe env ord [] (finiteWidthSpine495 fs) probe := by
  induction fs generalizing probe with
  | nil => cases probe <;> simp [finiteWidthSpine495,MaskedProbeStep]
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    have noHead := clean k (by simp)
    have noTail : ∀ l ∈ tl.map Prod.fst, l ∉ hidden := by
      intro l seen
      exact clean l (List.mem_cons_of_mem _ seen)
    cases probe <;> simp [finiteWidthSpine495,MaskedProbeStep,noHead,ih noTail]

private theorem finite_width_has_required_field495 (hidden : List Nat)
    (fs : List (Nat × CommonNominalFullDemand.Ty Row)) (key : Nat)
    (env : Environment Row) (ord : CommonNominalFullDemand.Ty Row → CommonNominalFullDemand.Ty Row → Prop) :
    MaskedProbeStep Common.rowLe env ord hidden (finiteWidthSpine495 fs) (.field key .trivial) ↔
      key ∈ fs.map Prod.fst ∧ key ∉ hidden := by
  induction fs with
  | nil => simp [finiteWidthSpine495,MaskedProbeStep]
  | cons entry tl ih =>
    rcases entry with ⟨k,v⟩
    by_cases eq : key = k
    · subst key
      by_cases has : k ∈ hidden
      · simp [finiteWidthSpine495,MaskedProbeStep,has,ih]
      · simp [finiteWidthSpine495,MaskedProbeStep,has,CommonNominalFullDemand.maskedProbeStep_trivial]
    · simp [finiteWidthSpine495,MaskedProbeStep,eq,ih]

theorem masked_width_spine_required_probe495 (hidden : List Nat)
    (fs : List (Nat × Ty)) (key depth rank : Nat) (env : Environment Row) :
    ProbeAt Common.rowLe rank env (observeTy depth (mask hidden (widthSpineValue495 fs)))
      (.field key .trivial) ↔ key ∈ fs.map Prod.fst ∧ key ∉ hidden := by
  have labels : ((fs.map fun row => (row.1,nodeAt495 depth row.2)).map Prod.fst) =
      fs.map Prod.fst := by simp [List.map_map,Function.comp_def]
  cases rank <;>
    simp only [mask,observeTy,CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,
      CommonNominalFullDemand.maskedProbeStep_mask] <;>
    change MaskedProbeStep Common.rowLe env _ hidden (observeTy depth (widthSpineValue495 fs))
      (.field key .trivial) ↔ _ <;>
    rw [observe_width_spine495,finite_width_has_required_field495,labels]

theorem width_spine_mask_identity_iff495 (hidden : List Nat) (fs : List (Nat × Ty)) :
    Equivalent (mask hidden (widthSpineValue495 fs)) (widthSpineValue495 fs) ↔
      WidthMaskClean495 hidden fs := by
  constructor
  · intro eq k used buried
    let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
    have noMask := (masked_width_spine_required_probe495 [] fs k 1 0 env).mpr
      ⟨used,by simp⟩
    have bare := (producerEq_iff_probe _ _).mp
      ⟨(CommonNominalFullCarrier.common_mask_nil _).1 1,
        (CommonNominalFullCarrier.common_mask_nil _).2 1⟩ 0 env (.field k .trivial) |>.mp noMask
    have hiddenProof := (producerEq_iff_probe _ _).mp ⟨eq.1 1,eq.2 1⟩ 0 env (.field k .trivial) |>.mpr bare
    exact ((masked_width_spine_required_probe495 hidden fs k 1 0 env).mp hiddenProof).2 buried
  · intro clean
    have proof (depth : Nat) : ProducerEq Common.rowLe
        (observeTy depth (mask hidden (widthSpineValue495 fs))) (observeTy depth (widthSpineValue495 fs)) := by
      apply (producerEq_iff_probe _ _).mpr
      intro rank env probe
      let rows := fs.map fun row => (row.1,nodeAt495 depth row.2)
      have safe : ∀ k ∈ rows.map Prod.fst, k ∉ hidden := by
        simpa [rows,WidthMaskClean495,List.map_map,Function.comp_def] using clean
      cases rank <;>
        simp only [mask,observeTy,CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,
          CommonNominalFullDemand.maskedProbeStep_mask] <;>
        change MaskedProbeStep Common.rowLe env _ hidden (observeTy depth (widthSpineValue495 fs)) probe ↔
          MaskedProbeStep Common.rowLe env _ [] (observeTy depth (widthSpineValue495 fs)) probe <;>
        rw [observe_width_spine495] <;> exact finite_width_mask_clean_probe495 hidden rows safe env _ probe
    exact ⟨fun d => (proof d).1,fun d => (proof d).2⟩

theorem width_spine_has_width_profile495 (hidden : List Nat) (fs : List (Nat × Ty)) :
    HasWidthNonFieldProfile495 hidden (widthSpineValue495 fs) := by
  intro depth rank env obs off
  cases fs with
  | nil =>
    cases rank <;> cases obs <;> simp_all [widthSpineValue495,mask,observeTy,
      CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep,isField]
  | cons entry tl =>
    rcases entry with ⟨k,v⟩
    cases rank <;> cases obs <;> simp_all [widthSpineValue495,record,mask,observeTy,
      CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep,isField]

theorem masked_parent_is_raw_width_tail_iff495 (label : Nat) (field : Ty) (fs : List (Nat × Ty)) :
    Equivalent (mask [label] (record label field (widthSpineValue495 fs))) (widthSpineValue495 fs) ↔
      label ∉ fs.map Prod.fst := by
  have outer := (mask_hidden_prefix_cancels_iff495 [label] label field _ (by simp)).mpr
    (width_spine_has_width_profile495 [label] fs)
  have clean : WidthMaskClean495 [label] fs ↔ label ∉ fs.map Prod.fst := by
    constructor
    · intro h mem; exact h label mem (by simp)
    · intro no k there here
      have eq : k = label := by simpa using here
      exact no (eq ▸ there)
  exact ⟨fun same => clean.mp ((width_spine_mask_identity_iff495 _ _).mp (eqv_trans (eqv_symm outer) same)),
    fun no => eqv_trans outer ((width_spine_mask_identity_iff495 _ _).mpr (clean.mpr no))⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
