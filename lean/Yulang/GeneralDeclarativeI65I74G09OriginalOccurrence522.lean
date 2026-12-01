import Yulang.GeneralDeclarativeI65I74G09AllCandidateModel522

set_option maxHeartbeats 52000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 visible485 PreElection485)

/-- Not merely “there exists some witness for this declaration”: this
indexes the same positive evidence as the actual consumed roster. -/
inductive OriginalHitInG09Tape522 {p : FullProblem} {s : SourceLedger502 p} :
    {start : Nat} → {ds : List Declaration} → G09Roster522 s start ds →
      (i raw : Nat) → (d : Declaration) → Assessment522 s i raw d → Prop where
  | here {i raw d ds} {seat : OriginalRosterCell485 p i (raw,d)}
      {found : Assessment522 s i raw d} {tail : G09Roster522 s (i+1) ds}
      (yes : found.isMatch = true) : OriginalHitInG09Tape522 (.cons seat found tail) i raw d found
  | there {i raw d ds} {seat : OriginalRosterCell485 p i (raw,d)}
      {first : Assessment522 s i raw d} {tail : G09Roster522 s (i+1) ds}
      {j atRaw seen} {found : Assessment522 s j atRaw seen}
      (hit : OriginalHitInG09Tape522 tail j atRaw seen found) :
      OriginalHitInG09Tape522 (.cons seat first tail) j atRaw seen found

theorem an_original_g09_hit_has_its_own_raw_slot_and_stored_positive_assessment522
    {p : FullProblem} {s : SourceLedger502 p} {start ds} {t : G09Roster522 s start ds}
    {i raw d} {a : Assessment522 s i raw d}
    (seen : OriginalHitInG09Tape522 t i raw d a) :
    start ≤ i ∧ OriginalRosterCell485 p i (raw,d) ∧ a.isMatch = true := by
  induction seen with
  | @here i raw d ds seat a tail good => exact ⟨Nat.le_refl _,seat,good⟩
  | @there i raw d ds seat a tail j atRaw seen found _ ih =>
    exact ⟨Nat.le_trans (Nat.le_succ _) ih.1,ih.2⟩

theorem the_collected_ids_are_exactly_the_hits_reached_in_the_same_original_tape522
    {p : FullProblem} {s : SourceLedger502 p} {start ds} (t : G09Roster522 s start ds) (id : Nat) :
    id ∈ t.matchIds ↔
      ∃ (i raw : Nat) (d : Declaration) (a : Assessment522 s i raw d),
        OriginalHitInG09Tape522 t i raw d a ∧ d.id = id := by
  constructor
  · intro seen
    induction t with
    | nil => simp [G09Roster522.matchIds] at seen
    | @cons i raw d ds seat a tail ih =>
      by_cases positive : a.isMatch = true
      · simp only [G09Roster522.matchIds,positive,ite_true,List.mem_cons] at seen
        rcases seen with atId|later
        · exact ⟨i,raw,d,a,.here positive,atId.symm⟩
        · obtain ⟨j,r,d,a,hit,atId⟩ := ih later
          exact ⟨j,r,d,a,.there hit,atId⟩
      · have no : a.isMatch = false := Bool.eq_false_iff.mpr positive
        simp only [G09Roster522.matchIds,no,Bool.false_eq_true,ite_false] at seen
        obtain ⟨j,r,d,a,hit,atId⟩ := ih seen
        exact ⟨j,r,d,a,.there hit,atId⟩
  · rintro ⟨i,raw,d,a,hit,rfl⟩
    induction hit with
    | here good => simp [G09Roster522.matchIds,good]
    | there _ ih =>
      simp only [G09Roster522.matchIds]
      split
      · exact List.mem_cons_of_mem _ ih
      · exact ih

theorem the_stable_report_includes_every_actual_matching_identity_once_and_only_actual_matching_identities522
    {p : FullProblem} {s : SourceLedger502 p} {t : G09Roster522 s 0 (visible485 p)}
    {epoch : G09Epoch522} {gate : Option PreElection485} {claimed : List Nat} {report : Checker408.Result}
    (ok : checkStableG09Ambiguity522 t epoch gate claimed report = true) :
    claimed.Nodup ∧ ∀ id, id ∈ claimed ↔
      ∃ (i raw : Nat) (d : Declaration) (a : Assessment522 s i raw d),
        OriginalHitInG09Tape522 t i raw d a ∧ d.id = id := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ :=
    (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp ok
  refine ⟨canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522 _,?_⟩
  intro id
  exact (List.mem_eraseDups (l:=t.matchIds)).trans
    (the_collected_ids_are_exactly_the_hits_reached_in_the_same_original_tape522 t id)

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
