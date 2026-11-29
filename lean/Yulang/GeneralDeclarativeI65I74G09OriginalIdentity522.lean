import Yulang.GeneralDeclarativeI65I74G09ExactDiagnostic522

set_option maxHeartbeats 40000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 visible485 PreElection485)

theorem canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522
    (ids : List Nat) : ids.eraseDups.Nodup := by
  cases ids with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522 _⟩
    intro seen
    have test := (List.mem_filter.mp (List.mem_eraseDups.mp seen)).2
    simp at test
termination_by ids.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522
    (ids : List Nat) : 2 ≤ ids.eraseDups.length ↔
      ∃ a b, a ∈ ids ∧ b ∈ ids ∧ a ≠ b := by
  have unique := canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522 ids
  have same (z : Nat) := @List.mem_eraseDups Nat _ _ z ids
  cases seen : ids.eraseDups with
  | nil =>
    constructor
    · simp
    · rintro ⟨a,b,ha,_,_⟩
      have never := (same a).mpr ha
      simp [seen] at never
  | cons a rest =>
    cases rest with
    | nil =>
      constructor
      · simp
      · rintro ⟨x,y,memx,memy,different⟩
        have sx : x = a := by simpa [seen] using (same x).mpr memx
        have sy : y = a := by simpa [seen] using (same y).mpr memy
        exact False.elim (different (sx.trans sy.symm))
    | cons b bs =>
      constructor
      · intro _
        rw [seen,List.nodup_cons] at unique
        exact ⟨a,b,(same a).mp (by simp [seen]),(same b).mp (by simp [seen]),
          fun e => unique.1 (e.symm ▸ List.mem_cons_self)⟩
      · intro _
        simp

theorem every_id_in_the_original_tapes_match_list_is_a_real_match_evidence_at_an_actual_slot522
    {p : FullProblem} {s : SourceLedger502 p} {i ds}
    (t : G09Roster522 s i ds) (id : Nat) (seen : id ∈ t.matchIds) :
    ∃ (j raw : Nat) (d : Declaration) (a : Assessment522 s j raw d),
      i ≤ j ∧ OriginalRosterCell485 p j (raw,d) ∧ d.id = id ∧ a.isMatch = true := by
  induction t with
  | nil => simp [G09Roster522.matchIds] at seen
  | @cons i raw d ds original a rest ih =>
    by_cases positive : a.isMatch = true
    · simp only [G09Roster522.matchIds,positive,ite_true,List.mem_cons] at seen
      rcases seen with rfl|seen
      · exact ⟨i,raw,d,a,Nat.le_refl _,original,rfl,positive⟩
      · obtain ⟨j,r,e,evidence,ordered,seat,key,hit⟩ := ih seen
        exact ⟨j,r,e,evidence,Nat.le_trans (Nat.le_succ _) ordered,seat,key,hit⟩
    · have negative : a.isMatch = false := Bool.eq_false_iff.mpr positive
      simp only [G09Roster522.matchIds,negative,Bool.false_eq_true,ite_false] at seen
      obtain ⟨j,r,e,evidence,ordered,seat,key,hit⟩ := ih seen
      exact ⟨j,r,e,evidence,Nat.le_trans (Nat.le_succ _) ordered,seat,key,hit⟩

theorem two_distinct_real_implementation_ids_underlie_any_accepted_stable_report522
    {p : FullProblem} {s : SourceLedger502 p} (t : G09Roster522 s 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) (claimed : List Nat) (report : Checker408.Result)
    (ok : checkStableG09Ambiguity522 t epoch gate claimed report = true) :
    claimed.Nodup ∧ ∃ a b, a ∈ claimed ∧ b ∈ claimed ∧ a ≠ b ∧
      ∃ (i j raw₁ raw₂ : Nat) (d₁ d₂ : Declaration),
        OriginalRosterCell485 p i (raw₁,d₁) ∧ OriginalRosterCell485 p j (raw₂,d₂) ∧
        d₁.id = a ∧ d₂.id = b ∧ raw₁ ≠ raw₂ := by
  obtain ⟨_,_,_,_,many,rfl,_⟩ :=
    (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp ok
  constructor
  · exact canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522 _
  · obtain ⟨a,b,ha,hb,different⟩ :=
      (distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522 t.matchIds).mp many
    obtain ⟨i,raw₁,d₁,_,_,at₁,id₁,_⟩ :=
      every_id_in_the_original_tapes_match_list_is_a_real_match_evidence_at_an_actual_slot522 t a ha
    obtain ⟨j,raw₂,d₂,_,_,at₂,id₂,_⟩ :=
      every_id_in_the_original_tapes_match_list_is_a_real_match_evidence_at_an_actual_slot522 t b hb
    refine ⟨a,b,List.mem_eraseDups.mpr ha,List.mem_eraseDups.mpr hb,different,
      i,j,raw₁,raw₂,d₁,d₂,at₁,at₂,id₁,id₂,?_⟩
    intro collapse
    have same := at₁.2.2
    change (CandidateTape485.declared485 p)[raw₁]? = some d₁ at same
    rw [collapse,at₂.2.2] at same
    exact different (id₁.symm.trans ((congrArg Declaration.id (Option.some.inj same)).symm.trans id₂))

theorem any_number_of_copies_of_one_original_declaration_is_never_ambiguity522 (id : Nat) (copies : Nat) :
    ¬ 2 ≤ (List.replicate copies id).eraseDups.length := by
  intro many
  obtain ⟨a,b,ma,mb,no⟩ :=
    (distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522 _).mp many
  have a := List.eq_of_mem_replicate ma
  have b := List.eq_of_mem_replicate mb
  exact no (a.trans b.symm)

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
