import Yulang.GeneralDeclarativeI65I74G09OriginalIdentity522
import Yulang.GeneralDeclarativeI65I74G09OriginalSourceTape522
import Yulang.GeneralDeclarativeI65I74X6AmbiguousEntry417

set_option maxHeartbeats 42000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485 (visible485 PreElection485)
open GeneralDeclarativePriority321 (RootRecurs)

def G09StableScope522 {p : FullProblem} {s : SourceLedger502 p} (t : G09Roster522 s 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) : Prop :=
  epoch = .stableFileEnd ∧ ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
    gate = some (.allSafe t.rawOrdinals) ∧ t.waiting = false

theorem after_a_stable_source_scope_the_canonical_report_is_accepted_exactly_when_real_ids_differ522
    {p : FullProblem} {s : SourceLedger502 p} (t : G09Roster522 s 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) (scope : G09StableScope522 t epoch gate) :
    checkStableG09Ambiguity522 t epoch gate t.canonicalIds X6Ambiguous417.report417 = true ↔
      ∃ a b, a ∈ t.matchIds ∧ b ∈ t.matchIds ∧ a ≠ b := by
  rw [← distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522,
    stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522]
  obtain ⟨phase,raw,valid,settled⟩ := scope
  exact ⟨fun h => h.2.2.2.2.1,fun many => ⟨phase,raw,valid,settled,many,rfl,rfl,rfl,rfl⟩⟩

/-- Reports retain the current order; final ambiguity as a verdict
does not depend on that order once the actual matching ID set and each
original priority scope have been supplied independently. -/
theorem stable_ambiguity_as_a_verdict_does_not_depend_on_the_order_of_real_candidate_ids522
    {p q : FullProblem} {s : SourceLedger502 p} {u : SourceLedger502 q}
    (t : G09Roster522 s 0 (visible485 p)) (v : G09Roster522 u 0 (visible485 q))
    {old new : G09Epoch522} {g h : Option PreElection485}
    (a : G09StableScope522 t old g) (b : G09StableScope522 v new h)
    (same : ∀ id, id ∈ t.matchIds ↔ id ∈ v.matchIds) :
    checkStableG09Ambiguity522 t old g t.canonicalIds X6Ambiguous417.report417 =
      checkStableG09Ambiguity522 v new h v.canonicalIds X6Ambiguous417.report417 := by
  apply Bool.eq_iff_iff.mpr
  rw [after_a_stable_source_scope_the_canonical_report_is_accepted_exactly_when_real_ids_differ522 t old g a,
    after_a_stable_source_scope_the_canonical_report_is_accepted_exactly_when_real_ids_differ522 v new h b]
  constructor <;> rintro ⟨i,j,ri,rj,ne⟩
  · exact ⟨i,j,(same _).mp ri,(same _).mp rj,ne⟩
  · exact ⟨i,j,(same _).mpr ri,(same _).mpr rj,ne⟩

theorem old_guarded_tape_keeps_its_waiting_exact_ordinals_and_matching_ids_when_read_by_g09522
    {p : FullProblem} {s : SourceLedger502 p} {i ds}
    (t : GuardedG08Roster520 s (PlainSourceRows518 s) i ds) :
    (G09Roster522.ofGuarded520 t).rawOrdinals = t.summary.raw ∧
    (G09Roster522.ofGuarded520 t).waiting = t.summary.waiting ∧
    (G09Roster522.ofGuarded520 t).matchIds = t.summary.positives.map (fun c => c.decl.id) := by
  induction t with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons seat assessment rest ih =>
    rcases ih with ⟨ar,aw,ai⟩
    cases assessment with
    | unchanged old =>
      cases old <;>
        simp [G09Roster522.ofGuarded520,G09Roster522.rawOrdinals,G09Roster522.waiting,G09Roster522.matchIds,
          Assessment522.isMatch,Assessment522.isWaiting,GuardedG08Roster520.summary,ar,aw,ai]
    | guarded _ =>
      simp [G09Roster522.ofGuarded520,G09Roster522.rawOrdinals,G09Roster522.waiting,G09Roster522.matchIds,
        Assessment522.isMatch,Assessment522.isWaiting,GuardedG08Roster520.summary,ar,aw,ai]

theorem an_exact_ambiguity_of_the_same_old_guarded_scope_cannot_coexist_with_a_unique_selection522
    {p : FullProblem} {s : SourceLedger502 p}
    (t : GuardedG08Roster520 s (PlainSourceRows518 s) 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) (claimed : List Nat) (r : Checker408.Result)
    (ok : checkStableG09Ambiguity522 (G09Roster522.ofGuarded520 t) epoch gate claimed r = true) :
    electGuardedSummary520 t.summary gate = none := by
  have exact :=
    (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp ok
  have mapped := (old_guarded_tape_keeps_its_waiting_exact_ordinals_and_matching_ids_when_read_by_g09522 t).2.2
  cases chosen : electGuardedSummary520 t.summary gate with
  | none => rfl
  | some c =>
    have one := ((the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520
      t.summary gate c).mp chosen).2.2.2
    have many := exact.2.2.2.2.1
    change 2 ≤ ((G09Roster522.ofGuarded520 t).matchIds.eraseDups).length at many
    rw [mapped,one] at many
    simp [List.eraseDups_cons] at many

theorem a_real_raw_root_cycle_cannot_be_overridden_by_any_stable_ambiguity_packet522
    {p : FullProblem} {s : SourceLedger502 p} (t : G09Roster522 s 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) (claimed : List Nat) (r : Checker408.Result)
    (cycle : RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    checkStableG09Ambiguity522 t epoch gate claimed r = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact ((stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp accepted).2.1 cycle

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
