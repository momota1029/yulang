import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereRecursive579

/-! A semantic countermodel to treating the original one-way RHS
bound as an equality. Tested against the already-declared ordinary
carrier, not against an inferred principal scheme or the K2 rule. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive
open CommonNominalFullCarrier (Ty Subtype Equivalent)
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeHead320 (Equation)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)

private theorem any_is_upper (t : Ty) : Subtype t .top := by
  intro depth
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs h
  change ProbeAt Common.rowLe rank env .top obs at h
  cases rank <;> cases obs <;> simp only [ProbeAt,ProbeStep,MaskedProbeStep] at h
  all_goals try contradiction
  all_goals exact CommonNominalFullDemand.probeStep_trivial _

def nextAtAny : Ty := CommonNominalFullCarrier.record (labelKey "next") .top .emptyRecord

def openReturnModel : Assignment := fun slot =>
  ⟨(if slot = rhsType 9 then nextAtAny else
    if slot = receiverType 10 then CommonNominalFullCarrier.nominal listKey [.inl .top] else .top),
    Common.rowEmpty⟩

private theorem all_third_bounds_fit_open_return : GeneralDeclarativeWhere319.Models
    thirdOrdinary.normal openReturnModel := by
  constructor
  · intro a bad
    exact False.elim (List.not_mem_nil bad)
  · intro pair member
    change pair ∈ [(37,36),(36,43),(43,36)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact any_is_upper nextAtAny
    · exact CommonNominalFullCarrier.subtype_refl .top
    · exact CommonNominalFullCarrier.subtype_refl .top

theorem all_actual_ordinary_rows_fit_the_open_return_model :
    GeneralDeclarativeHead320.Models thirdOrdinary openReturnModel := by
  refine ⟨all_third_bounds_fit_open_return,?_⟩
  intro r m
  change r ∈ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact GeneralNominalCenteredHeadMatPatternSemantics.eqv_refl _
  · exact GeneralNominalCenteredHeadMatPatternSemantics.eqv_refl _

theorem any_return_has_no_forced_record_head :
    ¬ Subtype (openReturnModel (returned 9)).1 (openReturnModel (rhsType 9)).1 := by
  change ¬ Subtype .top nextAtAny
  intro bad
  let env : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have yes : ProbeAt Common.rowLe 0 env (CommonNominalFullCarrier.observeTy 0 nextAtAny)
      .records := by trivial
  have no := (producerLe_iff_probe _ _).mp (bad 0) 0 env .records yes
  exact no

/-- Reject upgrading a raw subtype edge to semantic equality even
in the full nominal carrier, not merely in the shallow proof syntax. -/
theorem actual_third_constraints_do_not_force_item_equal_rhs :
    ∃ m, GeneralDeclarativeHead320.Models thirdOrdinary m ∧
      ¬ Equivalent (m (itemType 10)).1 (m (rhsType 9)).1 := by
  exact ⟨openReturnModel,all_actual_ordinary_rows_fit_the_open_return_model,
    fun same => any_return_has_no_forced_record_head same.1⟩

def loopBlock : CommonNominalSyntax.State Common.Row :=
  .block [.record (labelKey "next") (.inl 0) .emptyRecord] 0

def regularLoop : Ty := .record (labelKey "next") loopBlock .emptyRecord

theorem regular_loop_unfolds_at_every_depth (d : Nat) :
    CommonNominalFullCarrier.observeTy d regularLoop =
      CommonNominalFullCarrier.observeTy d
        (CommonNominalFullCarrier.record (labelKey "next") regularLoop .emptyRecord) := by
  change CommonNominalFullCarrier.observeTy d regularLoop =
    CommonNominalFullCarrier.observeTy d (.record (labelKey "next") (.node regularLoop) .emptyRecord)
  cases d <;> rfl

theorem regular_loop_is_its_shifted_record :
    Equivalent regularLoop (CommonNominalFullCarrier.record (labelKey "next") regularLoop .emptyRecord) := by
  constructor <;> intro d <;> rw [←regular_loop_unfolds_at_every_depth] <;>
    exact CommonNominalFullDemand.producerLe_refl _

def regularReturnModel : Assignment := fun slot =>
  ⟨(if slot = receiverType 10 then CommonNominalFullCarrier.nominal listKey [.inl regularLoop]
    else regularLoop),Common.rowEmpty⟩

theorem all_actual_ordinary_rows_fit_the_regular_return_model :
    GeneralDeclarativeHead320.Models thirdOrdinary regularReturnModel := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a bad
    exact False.elim (List.not_mem_nil bad)
  · intro pair m
    change pair ∈ [(37,36),(36,43),(43,36)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl <;> exact CommonNominalFullCarrier.subtype_refl regularLoop
  · intro q m
    change q ∈ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact GeneralNominalCenteredHeadMatPatternSemantics.eqv_refl _
    · exact regular_loop_is_its_shifted_record

theorem the_same_original_rows_admit_inequivalent_return_types :
    GeneralDeclarativeHead320.Models thirdOrdinary openReturnModel ∧
    GeneralDeclarativeHead320.Models thirdOrdinary regularReturnModel ∧
    ¬ Equivalent (openReturnModel (returned 9)).1 (regularReturnModel (returned 9)).1 := by
  refine ⟨all_actual_ordinary_rows_fit_the_open_return_model,
    all_actual_ordinary_rows_fit_the_regular_return_model,?_⟩
  intro same
  let env : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have yes : ProbeAt Common.rowLe 0 env (CommonNominalFullCarrier.observeTy 0 regularLoop)
      .records := by trivial
  exact (producerLe_iff_probe _ _).mp (same.1 0) 0 env .records yes

/-- Explicitly tie the two contrasting models to the actual old
problem reconstructed from the complete original third source. -/
theorem actual_third_tape_admits_two_distinct_ordinary_returns :
    ∃ t p s, Emit574.emit Third575.thirdFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      RawHandoff578.withWrittenRoot p s = some (RawHandoff578.atWrittenRoot p s 5) ∧
      let raw := InputCoordinates475.rawAt (RawHandoff578.atWrittenRoot p s 5)
      GeneralDeclarativeHead320.Models raw openReturnModel ∧
        GeneralDeclarativeHead320.Models raw regularReturnModel ∧
        ¬ Equivalent (openReturnModel (returned 9)).1 (regularReturnModel (returned 9)).1 := by
  obtain ⟨t,p,s,e,lp,ls,root,raw⟩ := actual_third_lowering_has_the_exact_raw_obstruction
  refine ⟨t,p,s,e,lp,ls,root,?_⟩
  simp only [raw]
  exact the_same_original_rows_admit_inequivalent_return_types

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
