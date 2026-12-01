import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502
import Yulang.GeneralDeclarativeI65I74G06OriginalLocation498
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414 (openRow openHead spanTailCode494 checkBackedTypedNonInt496
  a_backed_exact_expression_head_refutes_literal_int_in_every_model496)
open OpenTail414.SpecX4 (fullStrProblem494 strRow494 actualConflictClaim494 strSpan494
  strOutputReportTable496 strOutputReportAttached496 original realStrModel494 real_str_point_model_fits494)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 DeepHeadMeaning DeepHead frameWhereKids400)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeWitnessOrigins350 (visible)
open GeneralDeclarativeI65 (deep_heads_sound)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (Equivalent record)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

def strKey502 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),1,strRow494 1,.base .int,.base .str⟩

theorem strRoster502 : OriginalRosterCell485 fullStrProblem494 0 (0,original) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

def strFrame502 : AuthoredBodyFrame393 fullStrProblem494.old.state.core fullStrProblem494.old.root :=
  ⟨0,original,strRoster502.2.2,List.mem_of_getElem? strRoster502.1,
   ⟨fun _ _ => ⟨2,2,2⟩,fun _ _ => 0⟩,fun _ => ⟨2,2,2⟩⟩

def strSite502 : G06OriginalSite498 fullStrProblem494 :=
  (readG06OriginalLocation498 fullStrProblem494 strFrame502 ⟨0,0,8,0,0⟩).get (by decide +kernel)

def strReleased502 (released : Bool) (owner : Nat) : Prop := released = true ∧ owner = 77

def strProvenance502 (released : Bool) :
    Supported fullStrProblem494.old.state.core.current.ordinary (strReleased502 released) where
  derivesFrom e
    | .source => False
    | .output owner => e = strRow494 1 ∧ owner = 77
  ordinary := by
    intro row origin auth
    cases origin with
    | source => exact False.elim auth
    | output owner =>
      obtain ⟨rfl,rfl⟩ := auth
      exact (strOutputReportAttached496 []).produced _ List.mem_cons_self

theorem strBacked502 (released : Bool) (row : Equation) :
    row ∈ (restriction (strProvenance502 released)).equations ↔ released = true ∧ row = strRow494 1 := by
  rw [backed_iff]
  constructor
  · rintro ⟨origin,grant,available⟩
    cases available with
    | source => exact False.elim grant
    | completed done => exact ⟨done.1,grant.1⟩
  · rintro ⟨done,rfl⟩
    exact ⟨.output 77,⟨rfl,rfl⟩,.completed ⟨done,rfl⟩⟩

def strLedger502 (released : Bool) : SourceLedger502 fullStrProblem494 where
  done := strReleased502 released
  backed := strProvenance502 released
  table := strOutputReportTable496 (if released then [77] else [])
  frames := [strSite502]
  tableAttached := ⟨strOutputReportAttached496 _⟩
  released := by
    intro pair attached
    obtain rfl := List.mem_singleton.mp attached
    cases released <;> simp [strOutputReportTable496,strReleased502]
  visible := by
    intro row
    rw [strBacked502]
    cases released
    · change row ∈ ([] : List Equation) ↔ false = true ∧ row = strRow494 1
      simp
    · change row ∈ [strRow494 1] ↔ true = true ∧ row = strRow494 1
      simp

theorem declaredIntCode502 :
    GeneralNominalCenteredHeadMatExpressions.translate
      (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry
        fullStrProblem494.old.state.core.current).constructors
      (GeneralSourceMetadataRows291.interpretation
        fullStrProblem494.old.state.core.current.environment.source.snapshot)
      (openHead 20 9 8) = some (spanTailCode494 20 8) := by
  rfl

theorem real_released_scalar_field_is_a_positive_independent_source_clash502 :
    KnownClash502 (strLedger502 true) strKey502 := by
  refine ⟨original,openHead 20 9 8,⟨0,0,0⟩,spanTailCode494 20 8,.primitive (.scalar .int) [],
    [.field 20],strRoster502,rfl,rfl,rfl,declaredIntCode502,.field .here,rfl,
    .chase (expr := .record 20 (.variable 1) (.variable 2)) ?_ (.field .here),
    (strBacked502 true _).mpr ⟨rfl,rfl⟩,alias_refl _,rfl,?_⟩
  · exact List.mem_cons_self
  · decide +kernel

theorem the_same_documented_field_is_not_a_known_clash_before_completion502 :
    ¬ KnownClash502 (strLedger502 false) strKey502 := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,backed,_,_,_⟩
  exact Bool.noConfusion ((strBacked502 false _).mp backed).1

theorem real_source_stage_has_permission_local_meaning_and_a_known_conflict502 :
    (strLedger502 true).allowed strSite502 ∧
    readSourceFrame502 (strLedger502 true) [0] = some strSite502 ∧
    OriginalRequest502 fullStrProblem494.old.state fullStrProblem494.old.root strSite502.child ∧
    LocalVerdict502 (strLedger502 true) 0 0 original .rigidMismatch ∧
    KnownClash502 (strLedger502 true) strKey502 ∧
    Fits fullStrProblem494.old.state realStrModel494 := by
  exact ⟨List.mem_cons_self,rfl,
    .whereChild .root strFrame502 (List.mem_of_getElem? strSite502.childAt),
    ⟨strRoster502,strKey502,rfl,rfl,real_released_scalar_field_is_a_positive_independent_source_clash502⟩,
    real_released_scalar_field_is_a_positive_independent_source_clash502,real_str_point_model_fits494⟩

theorem oldBackedString502 :
    checkBackedTypedNonInt496 fullStrProblem494.old.state.core.current.ordinary
      (strOutputReportTable496 [77]) 1 = true := by decide +kernel

theorem original_string_field_rules_out_the_int_candidate_in_every_old_model502
    (m : I72.Model) (fit : Fits fullStrProblem494.old.state m) :
    ¬ ModelHead502 fullStrProblem494 m original := by
  rintro ⟨capture,read⟩
  change All₂ (DeepHeadMeaning fullStrProblem494.old.state.core m capture)
    [⟨0,0,0⟩] [openHead 20 9 8] at read
  cases read with
  | cons head _ =>
    cases head with
    | declared given _ _ _ =>
      have impossible := given.syntaxHead
      change GeneralDeclarationPatterns.Pattern.record _ _ _ = .app _ _ at impossible
      cases impossible
    | ordinary h =>
      have compiled := compiled_normalized (variables := variables capture m.assignment) declaredIntCode502
      have headSpan : Equivalent (m.assignment 0).1 (record 20 (.base .int) (m.assignment (capture 8).center).1) :=
        eqv_trans h.1 ⟨compiled.2,compiled.1⟩
      have originalRow := fit.1.1.2 (openRow 0 20 1 2) List.mem_cons_self
      change Equivalent (m.assignment 0).1 (record 20 (m.assignment 1).1 (m.assignment 2).1) at originalRow
      have both := eqv_trans ⟨originalRow.2,originalRow.1⟩ headSpan
      exact a_backed_exact_expression_head_refutes_literal_int_in_every_model496
        (strOutputReportAttached496 [77]) oldBackedString502 m.assignment fit.1.1
        (GeneralDeclarativeRecordIntervals330.projected_below 20 false
          (GeneralDeclarativeRecordIntervals330.direct ..) (GeneralDeclarativeRecordIntervals330.direct ..) both.1)

theorem the_real_positive_conflict_has_both_required_model_ranges502 :
    (∀ m : I72.Model, Fits fullStrProblem494.old.state m → ∀ capture,
      ¬ All₂ (DeepHead fullStrProblem494.old.state.core capture)
        fullStrProblem494.old.root.demand.arguments original.head) ∧
    (∀ m : I72.Model, FitsFull fullStrProblem494.state m →
      LocalModelEvidence502 (strLedger502 true) m 0 0 original .rigidMismatch) := by
  constructor
  · intro m fit capture input
    exact original_string_field_rules_out_the_int_candidate_in_every_old_model502 m fit
      ⟨capture,deep_heads_sound input m fit⟩
  · intro m fit
    exact ⟨strRoster502,original_string_field_rules_out_the_int_candidate_in_every_old_model502 m fit.1⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
