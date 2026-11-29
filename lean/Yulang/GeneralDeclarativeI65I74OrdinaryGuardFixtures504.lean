import Yulang.GeneralDeclarativeI65I74ScopedClashReceipt504

set_option maxHeartbeats 8000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardFixtures504
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 DeepHead)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarativeOrigins321 (Supported from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table)
open CommonNominalFullCarrier (subtype_refl)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open NativeCenter503 (original503 head503 point503 nativeOrigin503 fixedModes503 originalBundle503
  physicalString503 realProblem503 ledger503 clashKey503 actualFit503)
open G06Scope498
open Checker408 (Problem)

def guardedRawCycleRow504 : Equation := ⟨0,.variant 11 (.variable 0)⟩

def guardFixtureBuild504 (cyclic : Bool) : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile originalBundle503
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let raw := if cyclic then [physicalString503,guardedRawCycleRow504] else [physicalString503]
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,raw⟩,[]⟩,List.replicate 10 [],[],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61],⟨7,[point503],[]⟩⟩⟩

def ordinaryNominalProblem504 (cyclic : Bool) : FullProblem :=
  liftProblem ((guardFixtureBuild504 cyclic).get (by cases cyclic <;> decide +kernel))

def ordinaryNominalModel504 : I72.Model := ⟨fun _ => (.base .str,Common.rowEmpty),fun _ => none,fun _ => none⟩

theorem ordinary_nominal_fixture_has_a_real_old_fit504 :
    Fits (ordinaryNominalProblem504 false).old.state ordinaryNominalModel504 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro pair present
    change pair ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    change row ∈ [physicalString503] at present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row present
    change row ∈ [] at present
    cases present
  · intro read present
    change read ∈ [] at present
    cases present

private def ordinaryNominalBacked504 (cyclic : Bool) :
    Supported (ordinaryNominalProblem504 cyclic).old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
  | .source => row = physicalString503
  | .output _ => False
  ordinary := by
    intro row origin proof
    cases origin with
    | source => subst row; cases cyclic <;> exact List.mem_cons_self
    | output _ => exact False.elim proof

def ordinaryNominalLedger504 (cyclic : Bool) : SourceLedger502 (ordinaryNominalProblem504 cyclic) where
  done := fun _ => False
  backed := ordinaryNominalBacked504 cyclic
  table := ⟨[physicalString503],[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ mem => by
    obtain rfl := List.mem_singleton.mp mem
    cases cyclic <;> exact List.mem_cons_self,fun _ impossible => False.elim (List.not_mem_nil impossible)⟩⟩
  released := by intro _ impossible; cases impossible
  visible := by
    intro row
    change row ∈ [physicalString503] ↔ _
    rw [GeneralDeclarativeOrigins321.backed_iff]
    constructor
    · intro mem
      exact ⟨.source,List.mem_singleton.mp mem,.source⟩
    · rintro ⟨src,seen,available⟩
      cases available with
      | source => exact List.mem_singleton.mpr seen
      | completed notDone => exact False.elim notDone

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardFixtures504
