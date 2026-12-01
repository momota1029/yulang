import Yulang.GeneralDeclarativeI65I74G09ObservedSiblingEntry523
import Yulang.GeneralDeclarativeI65I74G09AutomaticSiblingFixture523

set_option maxHeartbeats 58000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)

private def alternateSiblingWriterFrame523 (unused : Nat) :
    AuthoredBodyFrame393 g09SiblingCore523 g09SiblingWriter523 :=
  {g09SiblingWriterFrame523 with placement := {g09SiblingWriterFrame523.placement with targets := fun _ _ => unused}}

private def alternateSiblingWriterEvent523 (unused : Nat) : Event g09SiblingState523 g09SiblingWriter523 where
  frame := alternateSiblingWriterFrame523 unused
  head := g09SiblingWriterHead523
  outputs i :=
    ⟨.explicit g09SiblingBody523,
     by have h : i = ⟨0,by decide⟩ := Fin.eq_of_val_eq (by
          change i.val = 0
          have k := i.isLt
          change i.val < 1 at k
          omega)
        subst i
        exact .explicit g09SiblingBody523 List.mem_cons_self rfl,
     g09SiblingIntPlan523,
     by
        change g09SiblingAtlas523.read g09SiblingWriter523 1 i (.explicit g09SiblingBody523) = some g09SiblingIntPlan523
        simp [g09SiblingAtlas523],
     .scalar 9 .int g09SiblingIntUse523 rfl,rfl⟩

private def alternatePhysicalSiblingWriter523 (rows : List (RetainedEquation g09SiblingState523)) (unused : Nat) :
    PhysicalEvent509 (g09SiblingAt523 rows) :=
  let old := g09SiblingWriterSelected523 (g09SiblingAt523 rows) rfl
  ⟨g09SiblingWriter523,alternateSiblingWriterEvent523 unused,
    ⟨old.tape,old.picked,old.origin,old.ordinal,old.head,⟨old.node.checked,fun _ _ => rfl⟩,old.safeRaw⟩⟩

private def arbitraryTargetProbe523 {rows} (e : PhysicalEvent509 (g09SiblingAt523 rows)) : Nat :=
  e.2.1.frame.placement.targets ⟨0,0,[],[]⟩ 0

theorem two_actual_g09_writer_events_can_differ_as_proof_data_but_have_the_same_observables523 :
    alternatePhysicalSiblingWriter523 [] 77 ≠ alternatePhysicalSiblingWriter523 [] 88 ∧
    SameG09EventObservation523 (alternatePhysicalSiblingWriter523 [] 77) (alternatePhysicalSiblingWriter523 [] 88) := by
  refine ⟨fun eq => ?_,rfl,rfl,rfl⟩
  have wrong := congrArg arbitraryTargetProbe523 eq
  cases wrong

def g09DuplicateObservableTable523 (rows : List (RetainedEquation g09SiblingState523)) (swap : Bool) :
    List (PhysicalEvent509 (g09SiblingAt523 rows)) :=
  (g09PhysicalSiblingTable523 rows).take 1 ++
    if swap then [alternatePhysicalSiblingWriter523 rows 88,alternatePhysicalSiblingWriter523 rows 77]
    else [alternatePhysicalSiblingWriter523 rows 77,alternatePhysicalSiblingWriter523 rows 88]

private def alternateSiblingOwnerFrame523 :
    AuthoredBodyFrame393 g09SiblingCore523 g09SiblingOwner523 :=
  {g09SiblingOwnerFrame523 with placement := {g09SiblingOwnerFrame523.placement with targets := fun _ _ => 74}}

private def conflictingPhysicalSiblingOwner523 (rows : List (RetainedEquation g09SiblingState523)) :
    PhysicalEvent509 (g09SiblingAt523 rows) :=
  let old := g09SiblingOwnerSelected523 (g09SiblingAt523 rows) rfl
  ⟨g09SiblingOwner523,⟨alternateSiblingOwnerFrame523,g09SiblingOwnerHead523,fun i => Fin.elim0 i⟩,
    ⟨old.tape,old.picked,old.origin,old.ordinal,old.head,⟨old.node.checked,fun _ _ => rfl⟩,old.safeRaw⟩⟩

theorem the_finite_observation_audit_accepts_irrelevant_placement_but_rejects_a_real_child_target_change523 :
    checkDistinctActualSiblingRequests523 (g09DuplicateObservableTable523 [] false) = false ∧
    checkG09TableObservations523 (g09DuplicateObservableTable523 [] false) = true ∧
    checkG09TableObservations523 (g09PhysicalSiblingTable523 [] ++ [conflictingPhysicalSiblingOwner523 []]) = false := by
  decide +kernel

def runG09DuplicateObservedProofs523 (applied swap : Bool) : Option Bool := do
  let retained := if applied then g09AfterRealSibling523.state.retained else []
  let p := g09SiblingAt523 retained
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  pure (checkG09WithObservedSiblingTable523 (g09DuplicateObservableTable523 retained swap)
    g09SiblingOwner523 0 0 true (g09SiblingReadCandidates523 retained)
    g09SiblingChecked523 g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt [57,58,59] X6Ambiguous417.report417)

theorem distinct_proof_events_with_one_observation_preserve_real_g09_before_and_after_the_sibling_write523 :
    runG09DuplicateObservedProofs523 false false = some false ∧
    runG09DuplicateObservedProofs523 false true = some false ∧
    runG09DuplicateObservedProofs523 true false = some true ∧
    runG09DuplicateObservedProofs523 true true = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
