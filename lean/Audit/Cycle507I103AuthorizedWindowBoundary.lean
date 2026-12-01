import Yulang.GeneralDeclarativeI65I74GuardedSupplyEnvelope507
import Yulang.GeneralDeclarativeI65I74WithheldOriginalClash507
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

/- Independent replay of the C504 fixture without importing another Audit.
The only change under test is the I-103 exact binder-window guard. -/
set_option maxHeartbeats 50000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ShapeFixture507
open GeneralDeclarativeI65 (Origin B6OccurrenceAtlas401)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeOrigins321 (Supported from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open CommonNominalFullCarrier (subtype_refl)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open NativeCenter503 (point503 fixedModes503 physicalString503)
open G06Scope498
open Checker408 (Problem)

private def pattern507 : Pattern := .app 10 [.app 9 []]
private def original507 : Declaration := ⟨83,7,[pattern507],[],[],[]⟩
private def bundle507 : InputBundle :=
  let ctor : List Row := [⟨9,some ⟨[],9⟩,.invariant⟩,⟨10,some ⟨[.type],10⟩,.invariant⟩]
  ⟨⟨.absent,ctor⟩,⟨.absent,ctor⟩,⟨0,[⟨7,1,[]⟩]⟩,[original507]⟩

private def modes507 : CommonDeclaredNominalInspection.Registry :=
  List.replicate 10 [] ++ [[⟨.value,.invariant⟩]]
private def native507 : Origin :=
  ⟨0,[62,0],.nominal 10 [.inl (.point (.ordinary (.var 0))) ]⟩
private def reflexive507 : PresenceNormalForm.Atom Nat := .tyLe (.var 0) (.var 0)
private def built507 : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile bundle507
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[reflexive507],[]⟩,[physicalString503]⟩,[]⟩,modes507,[native507],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[62],⟨7,[point503],[]⟩⟩⟩

private def problem507 : FullProblem := liftProblem (built507.get (by decide +kernel))
private def model507 : I72.Model := ⟨fun _ => (.base .str,Common.rowEmpty),fun _ => none,
  fun n => if n = 0 then some native507.endpoint else none⟩

theorem the_incompatible_shape_fixture_still_has_a_real_old_fit507 :
    Fits problem507.old.state model507 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ [reflexive507] at present
    obtain rfl := List.mem_singleton.mp present
    exact subtype_refl _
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
    change read ∈ [native507] at present
    obtain rfl := List.mem_singleton.mp present
    rfl

private def backed507 : Supported problem507.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
  | .source => row = physicalString503
  | .output _ => False
  ordinary := by
    intro row origin proof
    cases origin with
    | source => subst row; exact List.mem_cons_self
    | output _ => exact False.elim proof

private def ledger507 : SourceLedger502 problem507 where
  done := fun _ => False
  backed := backed507
  table := ⟨[physicalString503],[],[]⟩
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
    · rintro ⟨src,seen,available⟩
      cases available with
      | source => exact List.mem_singleton.mpr seen
      | completed notDone => exact False.elim notDone

private def key507 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),0,physicalString503,.nominal 10 1,.base .str⟩

private theorem known507 : KnownClash502 ledger507 key507 := by
  refine ⟨original507,pattern507,point503,.nominal 10 [.nominal 9 []],.nominal 10 [.nominal 9 []],[],
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    rfl,rfl,rfl,rfl,.here,rfl,.here,?_,alias_refl _,rfl,by decide⟩
  exact from_source backed507 rfl

private theorem actual_window507 :
    anyAuthorisedNativeWindow504 problem507.old.state.core point503 pattern507 = true := by
  let s := problem507.old.state.core
  have source : s.origins[0]? = some native507 := by rfl
  have ends : checkG06NativeEndpoints499 point503 s pattern507 native507 native507 = true := by decide +kernel
  have picked : readG06NativeSourcePair499 s point503 pattern507 0 0 =
      some (native507,native507) := by
    simp [readG06NativeSourcePair499,source,ends,Bind.bind,Option.bind]
  have license : GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment
      s.modes (10,1) = true := by decide +kernel
  have licensed : (GeneralDeclarativeWitnessSparseIntervals357.visited native507.endpoint ++
      GeneralDeclarativeWitnessSparseIntervals357.visited native507.endpoint).all
      (GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment s.modes) = true := by
    simp [native507, GeneralDeclarativeWitnessSparseIntervals357.visited,
      GeneralDeclarativeWitnessSparseIntervals357.visitedList, license]
  have emitted : CommonRecursiveNominalIntervals.compileInContext s.modes false
      native507.endpoint native507.endpoint = some (List.replicate 4 reflexive507) := by decide +kernel
  have listed : reflexive507 ∈ s.current.ordinary.normal.ordinary := by
    change reflexive507 ∈ [reflexive507]
    exact List.mem_cons_self
  have window : checkG06ModeWindow499 s point503 pattern507 0 0 = true := by
    simp [checkG06ModeWindow499,picked,checkG06DeclaredComparison499,licensed,emitted,listed]
  obtain ⟨mode,_⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 _ _ _ _ _ window
  exact (native_window_search_is_exact504 ..).mpr ⟨mode⟩

theorem authorized_window_with_unmatched_nominal_child_still_issues_the_old_clash507 :
    anyAuthorisedNativeWindow504 problem507.old.state.core point503 pattern507 = true ∧
    anyBinderEndpointNativeWindow505 problem507.old.state.core point503 pattern507 = false ∧
    readGuardedSourceClash507 ledger507 key507 [] = true ∧
    checkWithheldOriginalClash507 ledger507 key507 = false := by
  exact ⟨actual_window507,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem that_same_scoped_packet_still_refutes_the_original_head_in_a_real_fit507 :
    GuardedSourceClash507 ledger507 key507 ∧
    Fits problem507.old.state model507 ∧
    ¬ ModelHead502 problem507 model507 original507 := by
  have typed :=
    ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 ledger507 key507 []).mp
      authorized_window_with_unmatched_nominal_child_still_issues_the_old_clash507.2.2.1).1
  have onCell : OriginalRosterCell485 problem507 0 (0,original507) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  exact ⟨typed,the_incompatible_shape_fixture_still_has_a_real_old_fit507,
    guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507 onCell typed model507
      the_incompatible_shape_fixture_still_has_a_real_old_fit507⟩

#print axioms authorized_window_with_unmatched_nominal_child_still_issues_the_old_clash507
#print axioms that_same_scoped_packet_still_refutes_the_original_head_in_a_real_fit507

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ShapeFixture507
