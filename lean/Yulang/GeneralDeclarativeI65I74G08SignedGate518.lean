import Yulang.GeneralDeclarativeI65I74G08UniqueFromOriginalGate518
import Yulang.GeneralDeclarativeI65I74G05BareReceipt491

set_option maxHeartbeats 25000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeHead320 (Equation)
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

/-- The existing G05 receipt checker is the structural gate. The new
positive evidence can neither create nor override its signed result. -/
def selectG08WithOriginalSignedReceipt518 {p : FullProblem} {rows : List Equation} {n : Nat}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p rows) :=
  trySelectFromActualGate518 t (gateG05FixedReceipt491 p gd pos rel coords permit receipt)

theorem any_selected_g08_candidate_keeps_both_original_candidate_addresses_and_no_required_return518
    {p : FullProblem} {rows : List Equation} {n : Nat}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (actualAuthority : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (chosen : SelectedG08Cell518 p rows)
    (selected : selectG08WithOriginalSignedReceipt518 t gd pos rel coords permit receipt = some chosen) :
    OriginalRosterCell485 p chosen.visible (chosen.raw,chosen.decl) ∧
    (∀ i : Fin (visible485 p).length, ¬ IndependentScopedReturn487 p gd pos rel coords Allowed i.val) ∧
    t.positiveCells = [chosen] := by
  obtain ⟨_,gate,_,single⟩ := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518
    t _ chosen).mp selected
  unfold gateG05FixedReceipt491 at gate
  obtain ⟨⟨computed,bits⟩,ran,gated⟩ := Option.map_eq_some_iff.mp gate
  have signed := (a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    ran Allowed actualAuthority).2.2.2
  have safe := (safe_before_election_means_every_exact_slot_has_negative_result485 bits t.rawOrdinals).mp gated
  refine ⟨chosen.actual,?_,single⟩
  intro i recurs
  obtain ⟨ord,d,flag,atSource,atBit,th⟩ := signed.2 i
  have one := th.mpr recurs
  exact safe.2 ord (List.mem_of_getElem? (one ▸ atBit))

theorem a_computed_required_signed_cycle_blocks_even_a_verified_whole_plain_head518
    {p : FullProblem} {rows : List Equation} {n : Nat}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (hits : List Nat)
    (has : gateG05FixedReceipt491 p gd pos rel coords permit receipt = some (.recursive hits)) :
    selectG08WithOriginalSignedReceipt518 t gd pos rel coords permit receipt = none :=
  genuine_required_cycle_absence_or_changed_ordinal_list_never_yields_a_new_selected_candidate518
    t hits _ (.inr (.inl has))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
