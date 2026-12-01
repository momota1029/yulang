import Yulang.GeneralDeclarativeI65I74G08ActualComputedGuardedReport520

set_option maxHeartbeats 52000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open RetainedFull445 (FullProblem liftProblem)
open G06Scope498 (G06ConflictKey498)
open SourceSupport502 (SourceLedger502 readGuardedSourceClash507)
open CommonNominalFullCarrier (Ty variant)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def nestedScalarKey520 : Nat := 708
def nestedRivalDecl520 : Declaration :=
  {outerRivalDecl520 with head := [.variant fixtureTag517 (.app nestedScalarKey520 [])]}

def nestedClashBundle520 : InputBundle :=
  let more := openStructuralCatalog519 ++ [⟨nestedScalarKey520,some ⟨[],nestedScalarKey520⟩,.primitive (.scalar .int)⟩]
  ⟨⟨.absent,more⟩,⟨.absent,more⟩,outerMixedBundle520.roles,
    [literalNullaryChildDecl518,literalPlainDecl518,nestedRivalDecl520]⟩

def nestedClashEnvironment520 := (prepare nestedClashBundle520).get (by decide +kernel)
def nestedObservedPayload520 : Equation := ⟨31,.primitive .exactEmpty []⟩
def nestedBoundaryRows520 := signedOpenRows519 ++ [nestedObservedPayload520]

def nestedBoundaryCore520 : GeneralDeclarativeI65.State :=
  {outerMixedCore520 with current := {outerMixedCore520.current with
    environment := nestedClashEnvironment520,
    ordinary := ⟨⟨[],[]⟩,nestedBoundaryRows520⟩}}

def nestedBoundaryProblem520 : FullProblem :=
  liftProblem ⟨⟨nestedBoundaryCore520,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩

def nestedSourceTable520 : Table := ⟨nestedBoundaryRows520,[],[]⟩
def nestedSourceAttached520 : Attached nestedBoundaryCore520.current.ordinary nestedSourceTable520 :=
  (attach _ _).get (by decide +kernel)

def nestedBoundaryLedger520 : SourceLedger502 nestedBoundaryProblem520 where
  done := (· ∈ nestedSourceTable520.released)
  backed := support nestedSourceAttached520
  table := nestedSourceTable520
  frames := []
  tableAttached := ⟨nestedSourceAttached520⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff nestedSourceAttached520 e).symm

def genuineNestedClashKey520 : G06ConflictKey498 :=
  ⟨1,2,0,(10,11,12),31,nestedObservedPayload520,.base .int,.records⟩

theorem a_real_backed_nested_mismatch_is_not_a_direct_outer_variant_rival520 :
    allOriginalLowersReady520 nestedBoundaryLedger520 = true ∧
    readGuardedSourceClash507 nestedBoundaryLedger520 genuineNestedClashKey520 [] = true ∧
    (readGuardedOuterRival520 nestedBoundaryLedger520 1 2 nestedRivalDecl520 ⟨genuineNestedClashKey520,5,[]⟩).isSome =
      false ∧ (synthesizeReadyOuterRival520 nestedBoundaryLedger520 1 2 nestedRivalDecl520).isSome = false := by
  decide +kernel

def actualNestedClashModel520 : I72.Model :=
  {mergeFixtureModel517 with assignment := fun j =>
    (if j = 10 ∨ j = 11 ∨ j = 12 then variant fixtureTag517 .exactEmpty else .exactEmpty,Common.rowEmpty)}

theorem the_backed_nested_rival_boundary_also_has_an_actual_old_fitting_model520 :
    Fits nestedBoundaryProblem520.old.state actualNestedClashModel520 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row member
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at member
    cases member
  · intro row member
    change row ∈ ([] : List (Nat × Nat)) at member
    cases member
  · intro row member
    change row ∈ nestedBoundaryRows520 at member
    simp only [nestedBoundaryRows520,signedOpenRows519,openLowerDefinedCore519,wholeFixtureRows517,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact eqv_refl _
    · exact eqv_refl _
    · exact eqv_refl _
    · exact PlainMerged416.self_join_is_semantically_idempotent416 (.exactEmpty : Ty)
    · exact eqv_refl _
    · exact eqv_refl _
  · intro row member
    change row ∈ [] at member
    cases member
  · intro row member
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
