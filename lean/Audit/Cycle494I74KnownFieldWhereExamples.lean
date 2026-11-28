import Yulang.GeneralDeclarativeI65I74OriginalFieldConflict494
import Audit.Cycle494I74CorrelatedWhereExamples

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported from_source restriction)
open GeneralDeclarativeLowerKnown321 (Knows knows_row Delayed)
open RetainedFull445 (liftProblem FullProblem)
open CommonNominalFullCarrier (Ty record subtype_refl)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)
open Checker408 (Problem)

def strRow494 (slot : Nat) : Equation := ⟨slot,.primitive (.scalar .str) []⟩
def realStrPointRows494 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[openRow 0 20 1 2,strRow494 1]⟩
def realStrProblem494 : Problem := (build [original] realStrPointRows494).get (by decide +kernel)
def fullStrProblem494 : FullProblem := liftProblem realStrProblem494
def strSpan494 : RawWhereSpan494 := ⟨⟨0,0,0⟩,20,⟨1,1,1⟩,⟨2,2,2⟩,⟨0,0,0⟩⟩

def ordinaryStrView494 (n : Nat) : Ty :=
  if n = 0 then record 20 (.base .str) .emptyRecord else if n = 1 then .base .str else .emptyRecord
def realStrModel494 : GeneralDeclarativeI65.I72.Model :=
  ⟨fun n => (ordinaryStrView494 n,Common.rowEmpty),fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2) else none⟩

theorem real_str_point_model_fits494 : Fits realStrProblem494.state realStrModel494 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro pair mem; change pair ∈ ([] : List (Nat × Nat)) at mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,strRow494 1] at mem
    rcases List.mem_cons.mp mem with e|mem
    · subst row
      change CommonNominalFullCarrier.Equivalent
        (ordinaryStrView494 0) (record 20 (ordinaryStrView494 1) (ordinaryStrView494 2))
      change CommonNominalFullCarrier.Equivalent
        (record 20 (.base .str) .emptyRecord) (record 20 (.base .str) .emptyRecord)
      exact ⟨subtype_refl _,subtype_refl _⟩
    · cases List.mem_singleton.mp mem
      change CommonNominalFullCarrier.Equivalent (.base .str) (.base .str)
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ [⟨0,[22],openTerm 20 1 2⟩] at mem
    cases List.mem_singleton.mp mem
    rfl

def strSupport494 (done : Nat → Prop) : Supported realStrPointRows494 done where
  derivesFrom := fun e o => e = strRow494 1 ∧ o = .source
  ordinary := by intro e o h; rw [h.1]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem unknown_tail_and_actual_wrong_int_field_coexist494 (done : Nat → Prop) :
    Delayed (strSupport494 done) (literalTailWhereQuery494 fullStrProblem494 (⟨0,20,1,2⟩ : RawTailNames493)).demand ∧
    ∃ d : Declaration, CandidateTape485.OriginalRosterCell485 fullStrProblem494 0 (0,d) ∧
      ∀ capture : Nat → Capture,
      ¬ CommonRoleOutermostResolver.All₂ (DeepHead fullStrProblem494.old.state.core capture)
        fullStrProblem494.old.root.demand.arguments d.head := by
  have known : Knows (restriction (strSupport494 done)) 1 (.primitive (.scalar .str) 0) :=
    knows_row (code := .primitive (.scalar .str) []) (from_source _ ⟨rfl,rfl⟩) rfl
  have cert : checkOriginalRosterTailCandidate493 fullStrProblem494
      (strSpan494.names .lower) (⟨0,0,9,8,66⟩ : RawTailCandidateClaim493) = true := by decide +kernel
  obtain ⟨d,slot,shape⟩ :=
    (checkOriginalRosterTailCandidate493_exact _ _ _).mp cert
  refine ⟨(original_tail_where_delayed_iff_lower_unknown494 _ _ _).mpr ?_,
    d,slot,actual_opposite_open_field_excludes_its_named_head494 (p := fullStrProblem494)
      (a := strSpan494) (c := (⟨0,0,9,8,66⟩ : RawTailCandidateClaim493)) rfl shape ?_ (strSupport494 done)
      (show Inference.Base.str ≠ .int by decide) known realStrModel494 real_str_point_model_fits494⟩
  · intro tag visible
    obtain ⟨e,back,link,_⟩ := visible
    obtain ⟨o,⟨same,_⟩,_⟩ := (GeneralDeclarativeOrigins321.backed_iff (strSupport494 done) e).mp back
    subst e
    have sem := GeneralDeclarativeAliasMeaning321.alias_sound link realStrModel494.assignment
      (GeneralDeclarativeOrigins321.restrict_models (strSupport494 done) _ real_str_point_model_fits494.1.1)
    change CommonNominalFullCarrier.Equivalent .emptyRecord (.base .str) at sem
    have atZero := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (sem.1 0) 0
      ⟨fun _ => .bottom,fun _ => []⟩ (.base .str) rfl
    change False at atZero
    exact atZero
  · exact List.mem_cons_self

#print axioms real_str_point_model_fits494
#print axioms unknown_tail_and_actual_wrong_int_field_coexist494
def actualConflictClaim494 : RawTailCandidateClaim493 := ⟨0,0,9,8,66⟩
def actualScalarRowWire494 : OriginalOpenFieldConflictWire494 := ⟨1,.str⟩

theorem exact_original_scalar_location_not_just_an_unresolved_tail494 :
    checkOriginalOpenFieldConflict494 fullStrProblem494 strSpan494
      actualConflictClaim494 actualScalarRowWire494 = true ∧
    checkOriginalOpenFieldConflict494 fullStrProblem494 strSpan494
      actualConflictClaim494 {actualScalarRowWire494 with row := 0} = false ∧
    checkOriginalOpenFieldConflict494 fullStrProblem494 strSpan494
      actualConflictClaim494 {actualScalarRowWire494 with scalar := .int} = false ∧
    checkOriginalOpenFieldConflict494 fullStrProblem494 {strSpan494 with origins := ⟨0,1,0⟩}
      actualConflictClaim494 actualScalarRowWire494 = false ∧
    checkOriginalOpenFieldConflict494 fullStrProblem494 {strSpan494 with field := ⟨1,2,1⟩}
      actualConflictClaim494 actualScalarRowWire494 = false := by
  decide +kernel

def conflictOnlyOutput494 (done : Nat → Prop) : Supported realStrPointRows494 done where
  derivesFrom := fun e o => e = strRow494 1 ∧ o = .output 77
  ordinary := by intro e o h; rw [h.1]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem real_conflict_row_can_be_found_but_not_used_before_its_owner_is_done494
    (done : Nat → Prop) :
    checkOriginalOpenFieldConflict494 fullStrProblem494 strSpan494
      actualConflictClaim494 actualScalarRowWire494 = true ∧
    (GeneralDeclarativeOrigins321.Backed (conflictOnlyOutput494 done)
      (originalOpenFieldScalarRow494 strSpan494 actualScalarRowWire494) ↔ done 77) := by
  refine ⟨by decide +kernel,?_⟩
  constructor
  · rintro ⟨o,⟨_,specific⟩,available⟩
    subst o
    cases available with
    | completed evidence => exact evidence
  · intro ready
    exact ⟨.output 77,⟨rfl,rfl⟩,.completed ready⟩

theorem after_actual_completion_the_conflict_at_the_original_center_is_not_unknown494
    (done : Nat → Prop) (done77 : done 77) :
    ∃ d : Declaration, CandidateTape485.OriginalRosterCell485 fullStrProblem494 0 (0,d) ∧
      ∀ capture : Nat → Capture,
      ¬ CommonRoleOutermostResolver.All₂ (DeepHead fullStrProblem494.old.state.core capture)
        fullStrProblem494.old.root.demand.arguments d.head := by
  obtain ⟨found,back⟩ := real_conflict_row_can_be_found_but_not_used_before_its_owner_is_done494 done
  exact checked_scalar_conflict_with_backing_excludes_its_original_candidate_head494 found
    (conflictOnlyOutput494 done) (back.mpr done77) realStrModel494 real_str_point_model_fits494

#print axioms exact_original_scalar_location_not_just_an_unresolved_tail494
#print axioms real_conflict_row_can_be_found_but_not_used_before_its_owner_is_done494
#print axioms after_actual_completion_the_conflict_at_the_original_center_is_not_unknown494

end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
