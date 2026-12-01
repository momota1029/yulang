import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G08ProduceReadyOuterRival520

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522 (Assessment522 G09OriginalReader522)
open GeneralDeclarations (Declaration)
open WholeMerge517
open GeneralDeclarativeLowerKnown321 (Ready)

abbrev SourceRequest524 {p : FullProblem} (s : SourceLedger502 p) :=
  (i raw : Nat) → (d : Declaration) → OriginalRosterCell485 p i (raw,d) →
    Option (Sum (Assessment522 s i raw d) Unit)

/-- The negative lane may be requested, but the caller cannot supply
its outcome or replace a missing or explicitly waiting assessment.
I-103 readiness and the positive center clash are both checked. -/
def readRequestedGuarded524 {p : FullProblem} {s : SourceLedger502 p} (source : SourceRequest524 s) :
    G09OriginalReader522 s := fun i raw d cell => do
  match ← source i raw d cell with
  | .inl a => pure a
  | .inr () => (synthesizeReadyOuterRival520 s i raw d).map Assessment522.guardedMiss

theorem requested_guarded_reader_keeps_omission_and_actual_deferral_distinct524
    {p : FullProblem} {s : SourceLedger502 p} (source : SourceRequest524 s) {i raw d}
    (cell : OriginalRosterCell485 p i (raw,d)) :
    (source i raw d cell = none → readRequestedGuarded524 source i raw d cell = none) ∧
    (∀ actual, source i raw d cell = some (.inl actual) →
      readRequestedGuarded524 source i raw d cell = some actual) := by
  exact ⟨fun missing => by simp [readRequestedGuarded524,missing],
    fun a given => by simp [readRequestedGuarded524,given]⟩

theorem a_requested_guarded_miss_is_available_iff_its_rigid_evidence_and_readiness_are_real524
    {p : FullProblem} {s : SourceLedger502 p} (source : SourceRequest524 s) {i raw d}
    (cell : OriginalRosterCell485 p i (raw,d)) (request : source i raw d cell = some (.inr ())) :
    (∃ a : Assessment522 s i raw d, readRequestedGuarded524 source i raw d cell = some a ∧
      SourceMark524 a .incompatible) ↔
      Nonempty (GuardedOuterRival520 s i raw d) ∧ Ready s.backed p.old.root.demand := by
  rw [← a_ready_outer_rival_is_synthesized_iff_independently_certified_and_supported520]
  constructor
  · rintro ⟨a,seen,_⟩
    cases h : synthesizeReadyOuterRival520 s i raw d with
    | none => simp [readRequestedGuarded524,request,h] at seen
    | some r => rfl
  · intro yes
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨.guardedMiss r,by simp [readRequestedGuarded524,request,h],.guarded r⟩

theorem no_independent_ready_negative_means_refusal_not_a_guessed_mark524
    {p : FullProblem} {s : SourceLedger502 p} (source : SourceRequest524 s) {i raw d}
    (cell : OriginalRosterCell485 p i (raw,d)) (request : source i raw d cell = some (.inr ()))
    (notReady : ¬ Ready s.backed p.old.root.demand) :
    readRequestedGuarded524 source i raw d cell = none := by
  have h : synthesizeReadyOuterRival520 s i raw d = none := by
    cases h : synthesizeReadyOuterRival520 s i raw d with
    | none => rfl
    | some r =>
      exact False.elim (notReady ((a_ready_outer_rival_is_synthesized_iff_independently_certified_and_supported520 s i raw d).mp
        (by simp [h])).2)
  simp [readRequestedGuarded524,request,h]

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
