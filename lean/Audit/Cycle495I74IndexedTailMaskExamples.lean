import Yulang.GeneralDeclarativeI65I74OpenTailMaskModels495
import Audit.Cycle494I74CorrelatedWhereExamples

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Attached Table support visible_iff)
open GeneralDeclarativeLowerKnown321 (Ready Delayed knows_row)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeRecordSpine330 (Spine)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordResidual323 (withTail)
open CommonNominalFullCarrier (Ty Equivalent record mask subtype_refl)
open RetainedFull445 (FullProblem liftProblem)
open Checker408 (Problem)

def cleanRecordTail495 (key : Nat) : Expr :=
  withTail [(key,.primitive (.scalar .int) [])] (.primitive .emptyRecord [])

def childStoredRow495 (key : Nat) : Equation := ⟨2,cleanRecordTail495 key⟩
def pointTailRaw495 (value : Expr) : GeneralDeclarativeHead320.State :=
  {raw with equations := raw.equations ++ [⟨2,value⟩]}
def pointMaskClaim495 : RawWhereSpan494 := ⟨⟨0,0,0⟩,20,⟨1,1,1⟩,⟨2,2,2⟩,⟨0,0,0⟩⟩
def pointMaskReceipt495 (key : Nat) : IndexedWidthRead495 :=
  ⟨2,[(key,.primitive (.scalar .int) [])]⟩

def pointModelValue495 (tail : Ty) (slot : Nat) : Ty :=
  if slot = 0 then record 20 (.base .int) tail else if slot = 1 then .base .int else tail
def explicitPointModel495 (tail : Ty) : GeneralDeclarativeI65.I72.Model :=
  ⟨fun n => (pointModelValue495 tail n,Common.rowEmpty),fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2) else none⟩

def pointKnownMaskProblem495 (key : Nat) : Problem :=
  (build [original] (pointTailRaw495 (cleanRecordTail495 key))).get rfl

theorem point_quality_model_is_not_vacuous495 (key : Nat) :
    Fits (pointKnownMaskProblem495 key).state
      (explicitPointModel495 (record key (.base .int) .emptyRecord)) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro row mem; change row ∈ ([] : List (Nat × Nat)) at mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,intRow 1,childStoredRow495 key] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ ([⟨0,[22],openTerm 20 1 2⟩] : List Origin) at mem
    cases List.mem_singleton.mp mem
    rfl

def widthAuthoredTable495 (key : Nat) : Table := ⟨[childStoredRow495 key],[],[]⟩
def widthOnlyProducedTable495 (key : Nat) (released : List Nat) : Table :=
  ⟨[],[(childStoredRow495 key,77)],released⟩

def widthAuthoredAttached495 (key : Nat) :
    Attached (pointKnownMaskProblem495 key).state.core.current.ordinary (widthAuthoredTable495 key) where
  authored := by
    intro row h
    change row ∈ ([childStoredRow495 key] : List Equation) at h
    cases List.mem_singleton.mp h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  produced := by intro row h; cases h

def widthOnlyProducedAttached495 (key : Nat) (done : List Nat) :
    Attached (pointKnownMaskProblem495 key).state.core.current.ordinary
      (widthOnlyProducedTable495 key done) where
  authored := by intro row h; cases h
  produced := by
    intro row h
    change row ∈ ([(childStoredRow495 key,77)] : List (Equation × Nat)) at h
    cases List.mem_singleton.mp h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem two_real_point_cases_distinguish_retained_and_hidden_field495 :
    checkOriginalIndexedWidthRead495 (pointKnownMaskProblem495 99) pointMaskClaim495 .actual
      (widthAuthoredTable495 99) (pointMaskReceipt495 99) = true ∧
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 99) pointMaskClaim495 .actual
      (widthAuthoredTable495 99) (pointMaskReceipt495 99) = true ∧
    checkOriginalIndexedWidthRead495 (pointKnownMaskProblem495 20) pointMaskClaim495 .actual
      (widthAuthoredTable495 20) (pointMaskReceipt495 20) = true ∧
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 20) pointMaskClaim495 .actual
      (widthAuthoredTable495 20) (pointMaskReceipt495 20) = false := by decide +kernel

theorem the_computed_width_row_cannot_be_relabelled_or_readdressed495 :
    checkOriginalIndexedWidthRead495 (pointKnownMaskProblem495 99) pointMaskClaim495 .actual
      (widthAuthoredTable495 99) {(pointMaskReceipt495 99) with row := 1} = false ∧
    checkOriginalIndexedWidthRead495 (pointKnownMaskProblem495 99)
      {pointMaskClaim495 with tail := ⟨2,1,2⟩} .actual
      (widthAuthoredTable495 99) (pointMaskReceipt495 99) = false ∧
    checkOriginalIndexedWidthRead495 (pointKnownMaskProblem495 99)
      {pointMaskClaim495 with origins := ⟨0,1,0⟩} .actual
      (widthAuthoredTable495 99) (pointMaskReceipt495 99) = false := by decide +kernel

theorem a_real_clean_name_equals_the_mask_in_the_same_fit495 :
    let m := explicitPointModel495 (record 99 (.base .int) .emptyRecord)
    Fits (pointKnownMaskProblem495 99).state m ∧
    Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 := by
  have model := point_quality_model_is_not_vacuous495 99
  have exact := actual_indexed_mask_name_check_means_same_original_value495
    (p := pointKnownMaskProblem495 99) (a := pointMaskClaim495) (mode := .actual)
    (w := pointMaskReceipt495 99) (originsTable := widthAuthoredTable495 99)
    (widthAuthoredAttached495 99) (by decide +kernel) _ model
  exact ⟨model,exact.mp (by decide +kernel)⟩

theorem a_real_hidden_name_is_not_restored_in_the_same_fit495 :
    let m := explicitPointModel495 (record 20 (.base .int) .emptyRecord)
    Fits (pointKnownMaskProblem495 20).state m ∧
    ¬ Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 := by
  have model := point_quality_model_is_not_vacuous495 20
  have exact := actual_indexed_mask_name_check_means_same_original_value495
    (p := pointKnownMaskProblem495 20) (a := pointMaskClaim495) (mode := .actual)
    (w := pointMaskReceipt495 20) (originsTable := widthAuthoredTable495 20)
    (widthAuthoredAttached495 20) (by decide +kernel) _ model
  exact ⟨model,fun h => (by decide +kernel :
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 20) pointMaskClaim495 .actual
      (widthAuthoredTable495 20) (pointMaskReceipt495 20) ≠ true) (exact.mpr h)⟩

theorem the_same_physical_row_is_not_available_before_actual_release495 :
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 99) pointMaskClaim495 .lower
      (widthOnlyProducedTable495 99 []) (pointMaskReceipt495 99) = false ∧
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 99) pointMaskClaim495 .lower
      (widthOnlyProducedTable495 99 [70]) (pointMaskReceipt495 99) = false ∧
    checkOriginalIndexedMaskName495 (pointKnownMaskProblem495 99) pointMaskClaim495 .lower
      (widthOnlyProducedTable495 99 [77]) (pointMaskReceipt495 99) = true := by decide +kernel

theorem same_point_where_queries_change_readiness_only_after_supplied_owner_completion495 :
    let q := (spanWhereQuery494 (liftProblem (pointKnownMaskProblem495 99)) pointMaskClaim495).demand
    Delayed (support (widthOnlyProducedAttached495 99 [])) q ∧
      Ready (support (widthOnlyProducedAttached495 99 [77])) q := by
  refine ⟨(original_span_where_delayed_iff_lower_unknown494 _ _ _).mpr ?_,?_⟩
  · intro tag known
    obtain ⟨e,mem,_,_⟩ := known
    have impossible := (visible_iff (widthOnlyProducedAttached495 99 []) e).mp mem
    change e ∈ ([] : List Equation) at impossible
    cases impossible
  · exact backed_spine_at_the_actual_lower_makes_where_ready495 _ _ _
      (checked_indexed_width_read_supplies_its_backed_spine495 (p := pointKnownMaskProblem495 99)
        (a := pointMaskClaim495) (mode := .lower) (w := pointMaskReceipt495 99)
        (widthOnlyProducedAttached495 99 [77]) (by decide +kernel))

theorem one_original_x4_fixture_has_real_pending_in_both_mask_cases495 :
    ∃ a : OpenInput (build.get (by decide +kernel)).state (build.get (by decide +kernel)).root,
      ∃ first second : GeneralDeclarativeI65.I72.Model,
      Fits (build.get (by decide +kernel)).state first ∧
      Fits (build.get (by decide +kernel)).state second ∧
      Equivalent (mask [a.label] (first.assignment a.root).1) (first.assignment a.tail).1 ∧
      ¬ Equivalent (mask [a.label] (second.assignment a.root).1) (second.assignment a.tail).1 ∧
      ReportEvidence (build.get (by decide +kernel)).state first
        (build.get (by decide +kernel)).root pendingReport ∧
      ReportEvidence (build.get (by decide +kernel)).state second
        (build.get (by decide +kernel)).root pendingReport := by
  let p := build.get (by decide +kernel)
  apply same_checked_pending_report_has_two_mask_name_outcomes495 p wire (by decide +kernel)
  intro v _
  have isorig : v.pending.input.origin ∈ p.state.core.origins := v.pending.input.original
  change v.pending.input.origin ∈ ([⟨0,[22],openTerm 20 1 2⟩] : List Origin) at isorig
  rw [List.mem_singleton.mp isorig]
  rfl

#print axioms point_quality_model_is_not_vacuous495
#print axioms two_real_point_cases_distinguish_retained_and_hidden_field495
#print axioms the_computed_width_row_cannot_be_relabelled_or_readdressed495
#print axioms a_real_clean_name_equals_the_mask_in_the_same_fit495
#print axioms a_real_hidden_name_is_not_restored_in_the_same_fit495
#print axioms the_same_physical_row_is_not_available_before_actual_release495
#print axioms same_point_where_queries_change_readiness_only_after_supplied_owner_completion495
#print axioms one_original_x4_fixture_has_real_pending_in_both_mask_cases495
def originalExactTailRow495 : Equation := ⟨2,.primitive .exactEmpty []⟩
def actualExactTailProblem495 : Problem := (build [original]
  (pointTailRaw495 (.primitive .exactEmpty []))).get rfl
def exactTailSourceTable495 : Table := ⟨[originalExactTailRow495],[],[]⟩

def exactTailSourceAttached495 :
    Attached actualExactTailProblem495.state.core.current.ordinary exactTailSourceTable495 :=
  ⟨by
     intro row h
     change row ∈ [originalExactTailRow495] at h
     cases List.mem_singleton.mp h
     exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
   by intro row h; cases h⟩

theorem exact_tail_model_fits_the_actual_original_mode495 :
    Fits actualExactTailProblem495.state (explicitPointModel495 CommonNominalFullCarrier.exactEmpty) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro row mem; change row ∈ ([] : List (Nat × Nat)) at mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,intRow 1,originalExactTailRow495] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ ([⟨0,[22],openTerm 20 1 2⟩] : List Origin) at mem
    cases List.mem_singleton.mp mem
    rfl

theorem exact_terminal_has_a_ready_name_but_not_the_width_mask495 :
    let p := liftProblem actualExactTailProblem495
    let m := explicitPointModel495 CommonNominalFullCarrier.exactEmpty
    Ready (support exactTailSourceAttached495) (spanWhereQuery494 p pointMaskClaim495).demand ∧
    checkOriginalIndexedMaskName495 actualExactTailProblem495 pointMaskClaim495 .lower
      exactTailSourceTable495 ⟨2,[]⟩ = false ∧
    ¬ Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 := by
  have whereFrom : originalExactTailRow495 ∈ (restriction (support exactTailSourceAttached495)).equations :=
    (visible_iff exactTailSourceAttached495 originalExactTailRow495).mpr (by decide +kernel)
  have known : Spine (restriction (support exactTailSourceAttached495)) 2 [] (.primitive .exactEmpty []) :=
    .exactEnd (GeneralDeclarativeLowerKnown321.alias_refl _) whereFrom
  have outer : pointMaskClaim495.atMode actualExactTailProblem495 .lower :=
    (check_where_span_mode_exact494 _ _ _).mp (by decide +kernel)
  refine ⟨backed_spine_at_the_actual_lower_makes_where_ready495 _ _ _ known,by decide +kernel,?_⟩
  exact actual_backed_exact_end_does_not_equal_parent_mask495 outer
    (support exactTailSourceAttached495) known _ exact_tail_model_fits_the_actual_original_mode495

#print axioms exact_tail_model_fits_the_actual_original_mode495
#print axioms exact_terminal_has_a_ready_name_but_not_the_width_mask495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
