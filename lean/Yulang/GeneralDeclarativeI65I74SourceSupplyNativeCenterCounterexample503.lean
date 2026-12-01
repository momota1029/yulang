import Yulang.GeneralDeclarativeI65I74SourceSupplyModelRemainder503
import Yulang.GeneralDeclarativeI65I74G06MixedHead499

set_option maxHeartbeats 8000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.NativeCenter503
open GeneralDeclarativeI65 (Origin B6OccurrenceAtlas401 DeepHead deep_heads_sound)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeOrigins321 (Supported restriction from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (subtype_refl)
open G06Scope498
open Checker408 (Problem)

def head503 : Pattern := .app 9 []
def original503 : Declaration := ⟨81,7,[head503],[],[],[]⟩

def fixedModes503 : Source 0 0 0 :=
  ⟨[],Fin.elim0,Fin.elim0⟩

def originalBundle503 : InputBundle :=
  let constructors : List Row := [⟨9,some ⟨[],9⟩,.invariant⟩]
  ⟨⟨.absent,constructors⟩,⟨.absent,constructors⟩,⟨0,[⟨7,1,[]⟩]⟩,[original503]⟩

def physicalString503 : Equation := ⟨0,.primitive (.scalar .str) []⟩
def point503 : Capture := ⟨0,0,0⟩
def nativeOrigin503 : Origin := ⟨0,[61,0],.nominal 9 []⟩

def build503 : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile originalBundle503
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,[physicalString503]⟩,[]⟩,
     List.replicate 10 [],[nativeOrigin503],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61],⟨7,[point503],[]⟩⟩⟩

def realProblem503 : FullProblem :=
  liftProblem (build503.get (by decide +kernel))

def actualFit503 : I72.Model :=
  ⟨fun _ => (.base .str,Common.rowEmpty),fun _ => none,
    fun n => if n = 0 then some (.nominal 9 []) else none⟩

theorem changed_center_does_not_prevent_a_real_old_model503 :
    Fits realProblem503.old.state actualFit503 := by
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
    change read ∈ [nativeOrigin503] at present
    obtain rfl := List.mem_singleton.mp present
    rfl

theorem the_same_original_candidate_has_a_real_declared_native_head503 :
    All₂ (DeepHead realProblem503.old.state.core (fun _ => point503))
      realProblem503.old.root.demand.arguments original503.head := by
  refine .cons (checked_g06_mixed_head_is_original_deep_head499 _ _ _ _ (.native 0 0 2) ?_) .nil
  let s := realProblem503.old.state.core
  have source : s.origins[0]? = some nativeOrigin503 := by rfl
  have ends : checkG06NativeEndpoints499 point503 s head503 nativeOrigin503 nativeOrigin503 =
      true := by decide +kernel
  have picked : readG06NativeSourcePair499 s point503 head503 0 0 =
      some (nativeOrigin503,nativeOrigin503) := by
    simp [readG06NativeSourcePair499,source,ends,Bind.bind,Option.bind]
  have license : GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment
      s.modes (9,0) = true := by decide +kernel
  have licensed : (GeneralDeclarativeWitnessSparseIntervals357.visited nativeOrigin503.endpoint ++
      GeneralDeclarativeWitnessSparseIntervals357.visited nativeOrigin503.endpoint).all
      (GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment s.modes) = true := by
    simp [nativeOrigin503, GeneralDeclarativeWitnessSparseIntervals357.visited,
      GeneralDeclarativeWitnessSparseIntervals357.visitedList, license]
  have emitted : CommonRecursiveNominalIntervals.compileInContext s.modes false
      nativeOrigin503.endpoint nativeOrigin503.endpoint = some [] := by decide +kernel
  have head : checkG06Deep499 s (fun _ => point503) 2 false
      (GeneralDeclarationPatterns.normalize head503) nativeOrigin503.endpoint nativeOrigin503.endpoint = true :=
    by decide +kernel
  change checkG06MixedHead499 s (fun _ => point503) point503 head503 (.native 0 0 2) = true
  simp [checkG06MixedHead499,checkG06NativeHead499,picked,checkG06ModeWindow499,
    checkG06DeclaredComparison499,licensed,emitted,head]

private def table503 : Table := ⟨[physicalString503],[],[]⟩
private def rootedSupport503 :
    Supported realProblem503.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
    | .source => row = physicalString503
    | .output _ => False
  ordinary := by
    intro row origin proof
    cases origin with
    | source => subst row; exact List.mem_cons_self
    | output _ => exact False.elim proof

def ledger503 : SourceLedger502 realProblem503 where
  done := fun _ => False
  backed := rootedSupport503
  table := table503
  frames := []
  tableAttached := ⟨⟨fun _ mem => mem,fun _ impossible => False.elim (List.not_mem_nil impossible)⟩⟩
  released := by intro _ impossible; cases impossible
  visible := by
    intro row
    change row ∈ [physicalString503] ↔ _
    rw [GeneralDeclarativeOrigins321.backed_iff]
    constructor
    · intro mem
      exact ⟨.source,List.mem_singleton.mp mem,.source⟩
    · rintro ⟨o,source,available⟩
      cases available with
      | source => exact List.mem_singleton.mpr source
      | completed notDone => exact False.elim notDone

def clashKey503 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),0,physicalString503,.nominal 9 0,.base .str⟩

theorem unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503 :
    KnownClash502 ledger503 clashKey503 := by
  refine ⟨original503,head503,point503,.nominal 9 [],.nominal 9 [],[],
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    rfl,rfl,rfl,rfl,.here,rfl,.here,?_ ,alias_refl _,rfl,by decide⟩
  exact from_source rootedSupport503 rfl

theorem the_same_roster_cell_has_two_distinct_local_verdicts503 :
    LocalVerdict502 ledger503 0 0 original503 .rigidMatch ∧
    LocalVerdict502 ledger503 0 0 original503 .rigidMismatch := by
  have roster : OriginalRosterCell485 realProblem503 0 (0,original503) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  refine ⟨⟨roster,?match_⟩,⟨roster,?clash_⟩⟩
  · exact ⟨(fun _ => point503),the_same_original_candidate_has_a_real_declared_native_head503⟩
  · exact ⟨clashKey503,rfl,rfl,
      unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503⟩

theorem this_independent_original_ledger_has_no_source_model_soundness503 :
    ¬ SourceModelSound502 ledger503 := by
  intro assumed
  have roster : OriginalRosterCell485 realProblem503 0 (0,original503) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  exact assumed.oldClash clashKey503
    unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503
    original503 roster actualFit503 changed_center_does_not_prevent_a_real_old_model503 _
    the_same_original_candidate_has_a_real_declared_native_head503

theorem fixed_source_supply_does_not_hold_for_the_unlinked_native_and_ordinary_center503 :
    ¬ SourceSupply := by
  intro given
  exact this_independent_original_ledger_has_no_source_model_soundness503
    (source_supply_at_the_original_root502 given realProblem503 ledger503).2

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.NativeCenter503
