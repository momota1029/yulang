import Yulang.GeneralDeclarativeI65I74G08GuardedLowerReadiness520
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintExistence519

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open GeneralDeclarations (Declaration)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open TypedRootSafety482 (AllRootSafe)
open OpenTail414 (checkRawDemandCycle496)

theorem guarded_summary_has_the_length_of_the_actual_visible_roster520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : GuardedG08Roster520 s rows i ds) : t.summary.raw.length = ds.length := by
  induction t with
  | nil => rfl
  | cons _ one tail ih =>
    cases one with
    | guarded => simp [GuardedG08Roster520.summary,ih]
    | unchanged old => cases old <;> simp [GuardedG08Roster520.summary,ih]

theorem guarded_summary_keeps_each_original_visible_and_raw_pair520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : GuardedG08Roster520 s rows i ds) (j : Nat) {d : Declaration} (seen : ds[j]? = some d) :
    ∃ ord, t.summary.raw[j]? = some ord ∧ OriginalRosterCell485 p (i+j) (ord,d) := by
  induction t generalizing j with
  | nil => simp at seen
  | @cons i ord row ds cell one tail ih =>
    have raw : (GuardedG08Roster520.cons cell one tail).summary.raw = ord :: tail.summary.raw := by
      cases one with
      | guarded => rfl
      | unchanged original => cases original <;> rfl
    rw [raw]
    cases j with
    | zero =>
      have identify : row = d := by simpa using seen
      subst row
      exact ⟨ord,rfl,cell⟩
    | succ j =>
      obtain ⟨a,located,seat⟩ := ih j (by simpa using seen)
      exact ⟨a,located,by rwa [show i + j.succ = (i+1)+j by omega]⟩

theorem a_guarded_roster_and_its_open_signed_tape_have_the_same_full_raw_order520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : GuardedG08Roster520 s rows 0 (visible485 p)) {bits : List (Nat × Bool)} {recurs}
    (signed : G05ExactSignedRoster489 p recurs bits) :
    t.summary.raw = bits.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  by_cases inside : j < (visible485 p).length
  · obtain ⟨raw,d,flag,cell,seen,_⟩ := signed.2 ⟨j,inside⟩
    have actualDecl : (visible485 p)[j]? = some d := by
      exact cell.1
    obtain ⟨ord,retained,typed⟩ := guarded_summary_keeps_each_original_visible_and_raw_pair520 t j actualDecl
    rw [Nat.zero_add] at typed
    have ordExact : ord = raw := congrArg Prod.fst (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr typed).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell)))
    rw [retained,List.getElem?_map,seen,ordExact]
    rfl
  · rw [List.getElem?_eq_none (by
      simpa only [guarded_summary_has_the_length_of_the_actual_visible_roster520 t] using Nat.le_of_not_gt inside)]
    exact (List.getElem?_eq_none (by simpa only [List.length_map,signed.1] using Nat.le_of_not_gt inside)).symm

theorem absence_of_independent_returns_yields_the_unchanged_all_safe_gate_on_the_complete_order520
    {p : FullProblem} {s : SourceLedger502 p} {rows} (t : GuardedG08Roster520 s rows 0 (visible485 p))
    {bits : List (Nat × Bool)} {recurs}
    (exactRoster : G05ExactSignedRoster489 p recurs bits)
    (no : ∀ j : Fin (visible485 p).length, ¬ recurs j.val) :
    gate485 bits = .allSafe t.summary.raw := by
  apply (safe_before_election_means_every_exact_slot_has_negative_result485 ..).mpr
  refine ⟨a_guarded_roster_and_its_open_signed_tape_have_the_same_full_raw_order520 t exactRoster,?_⟩
  intro ord falseVisit
  obtain ⟨j,atJ⟩ := List.getElem?_of_mem falseVisit
  have bound : j < (visible485 p).length := exactRoster.1 ▸ (List.getElem?_eq_some_iff.mp atJ).1
  obtain ⟨o,d,flag,cell,read,means⟩ := exactRoster.2 ⟨j,bound⟩
  have equal : (o,flag) = (ord,true) := Option.some.inj (read.symm.trans atJ)
  exact no ⟨j,bound⟩ (means.mp (congrArg Prod.snd equal))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
