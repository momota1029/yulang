import Yulang.GeneralDeclarativeI65I74G05BareReceiptRoute491
import Yulang.GeneralDeclarativeI65I74G05SameFitK2Return489
import Yulang.GeneralDeclarativeI65I74G05AuthoredOrder489

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def forgetG05LocalVerdicts491 : G05Priority487 → PreElection485
  | .recursive hits => .recursive hits
  | .eligible marks => .allSafe (marks.map Prod.fst)

private theorem all_safe_g05_marks_keep_every_original_ordinal491 {n : Nat}
    (rows : List (G05CandidateRow487 n)) (noHits : reportedOriginalG05Cycles488 rows = []) :
    (rows.filterMap (fun row => match row.mark with
      | .requiredCycle => none
      | .nonrecursive v => some (row.ordinal,v))).map Prod.fst = rows.map G05CandidateRow487.ordinal := by
  induction rows with
  | nil => rfl
  | cons first tail ih =>
    cases flag : first.mark with
    | requiredCycle => simp [reportedOriginalG05Cycles488,flag] at noHits
    | nonrecursive v =>
      have rest : reportedOriginalG05Cycles488 tail = [] := by
        simpa [reportedOriginalG05Cycles488,flag] using noHits
      simp [flag,ih rest]

theorem an_exact_g05_report_priority_projects_to_its_very_same_signed_gate491
    {n : Nat} (r : G05Report487 n) (shape : r.priority = G05PriorityOfRows487 r.rows) :
    gate485 (g05SignsOfReport489 r) = forgetG05LocalVerdicts491 r.priority := by
  rw [shape]
  unfold gate485
  rw [positive_signs_of_g05_report_are_its_whole_original_ordered_hit_list489]
  change (match reportedOriginalG05Cycles488 r.rows with
      | [] => PreElection485.allSafe ((g05SignsOfReport489 r).map Prod.fst)
      | i::rest => PreElection485.recursive (i::rest)) =
    forgetG05LocalVerdicts491 (match reportedOriginalG05Cycles488 r.rows with
      | [] => G05Priority487.eligible (r.rows.filterMap fun (row : G05CandidateRow487 n) => match row.mark with
        | .requiredCycle => none | .nonrecursive v => some (row.ordinal,v))
      | i::rest => G05Priority487.recursive (i::rest))
  cases h : reportedOriginalG05Cycles488 r.rows with
  | nil =>
    change PreElection485.allSafe ((g05SignsOfReport489 r).map Prod.fst) =
      PreElection485.allSafe ((r.rows.filterMap fun (row : G05CandidateRow487 n) => match row.mark with
        | .requiredCycle => none | .nonrecursive v => some (row.ordinal,v)).map Prod.fst)
    apply congrArg PreElection485.allSafe
    rw [all_safe_g05_marks_keep_every_original_ordinal491 r.rows h]
    simp [g05SignsOfReport489,List.map_map,Function.comp_def]
  | cons i rest => rfl

/-- The signed part is independent of an executable local callback,
local proof format and the observation serialization. -/
theorem any_accepted_g05_full_report_has_the_same_bare_gate_as_any_valid_receipt_at_its_original_scope491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {wire : G05FiniteWitness487 n} {r : G05Report487 n}
    {receipt : G05SignedReceipt489 n} {checked : G05CheckedTape491 n}
    (ran : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (accepted : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr wire) = true) :
    checked.2 = g05SignsOfReport489 r ∧
      gateG05FixedReceipt491 p gd pos rel coords permit receipt = some (forgetG05LocalVerdicts491 r.priority) := by
  obtain ⟨computed,bits⟩ := checked
  obtain ⟨_,_,_,skeleton⟩ :=
    a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491 ran Allowed scope.1
  obtain ⟨actual,priority⟩ :=
    every_accepted_g05_full_report_has_original_signed_projection_without_local_protocol489 Allowed scope accepted
  have same := exact_g05_signed_roster_is_unique_in_original_order489 skeleton actual
  refine ⟨same,?_⟩
  simp [gateG05FixedReceipt491,ran,same,an_exact_g05_report_priority_projects_to_its_very_same_signed_gate491 r priority]

theorem a_positive_g05_bare_gate_has_all_and_only_original_ordered_hits_with_same_fit_evidence491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n} {hits : List Nat}
    (positive : gateG05FixedReceipt491 p gd pos rel coords permit receipt = some (.recursive hits))
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key) :
    hits ≠ [] ∧ List.Pairwise (· < ·) hits ∧
      (∀ ord, ord ∈ hits ↔ ∃ i : Fin (visible485 p).length, (∃ d, OriginalRosterCell485 p i.val (ord,d)) ∧
        IndependentScopedReturn487 p gd pos rel coords Allowed i.val) ∧
      ∀ ord ∈ hits, G05OriginalK2SlotProof489 p gd pos rel coords Allowed ord := by
  cases stage : recheckG05FixedTape491 p gd pos rel coords permit receipt with
  | none => simp [gateG05FixedReceipt491,stage] at positive
  | some checked =>
    obtain ⟨computed,bits⟩ := checked
    obtain ⟨_,_,_,ledger⟩ :=
      a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491 stage Allowed lawful
    have gate : gate485 bits = .recursive hits := by simpa [gateG05FixedReceipt491,stage] using positive
    obtain ⟨listed,nonempty⟩ := signed_gate_recursive_iff_it_returns_the_nonempty_exact_positive_subsequence489.mp gate
    have order := exact_g05_signed_roster_ordinals_strictly_follow_original_registration489 ledger
    refine ⟨nonempty,?_,?_,?_⟩
    · rw [listed]
      exact (order.filter Prod.snd).map Prod.fst (fun _ _ before => before)
    · intro ord
      rw [listed]
      exact an_original_ordinal_is_positive_exactly_when_its_visible_slot_really_recurs489 ledger ord
    · intro ord has
      cases coords with
      | nil =>
        have indexed : ord ∈ positiveOrdinals485 bits := listed ▸ has
        obtain ⟨i,_,impossible⟩ :=
          (an_original_ordinal_is_positive_exactly_when_its_visible_slot_really_recurs489 ledger ord).mp indexed
        exact False.elim (empty_original_g05_coordinates_never_have_an_independent_candidate_recursion489 i.val impossible)
      | cons first rest =>
        have replayed := (fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491
          p gd pos rel first rest permit receipt).symm.trans positive
        exact every_supplied_signed_g05_hit_has_same_fit_constructor_return_without_local_tokens489
          replayed Allowed lawful ord has

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
