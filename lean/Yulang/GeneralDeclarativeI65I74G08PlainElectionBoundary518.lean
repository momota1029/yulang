import Yulang.GeneralDeclarativeI65I74G08PlainOnlyPostfitReport518
import Yulang.GeneralDeclarativeI65I74G08SignedGate518

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

theorem a_complete_all_plain_tape_has_one_positive_for_each_actual_written_candidate518
    {p rows i ds} {t : ActualG08Roster518 p rows i ds} (all : AllCellsAreActualPlain518 t) :
    t.positiveCells.length = ds.length ∧ t.hasWaiting = false := by
  induction all with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    rcases ih with ⟨len,pass⟩
    exact ⟨congrArg Nat.succ len,pass⟩

theorem all_plain_election_can_only_select_when_the_original_visible_roster_is_one518
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p)) (c : SelectedG08Cell518 p rows)
    (yes : trySelectFromActualGate518 t (readOnlyPlainStructuralGate518 t) = some c) :
    visible485 p = [c.decl] ∧ c.visible = 0 ∧ rosterCell485 p 0 = some (c.raw,c.decl) := by
  obtain ⟨_,checked,_,one⟩ := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ c).mp yes
  have all := ((only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518 t).mp checked).2
  have count := (a_complete_all_plain_tape_has_one_positive_for_each_actual_written_candidate518 all).1
  have hlen : (visible485 p).length = 1 := by simpa [one] using count.symm
  have path := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr c.actual
  have loaded : (visible485 p)[c.visible]? = some c.decl := c.actual.1
  obtain ⟨d,only⟩ := List.length_eq_one_iff.mp hlen
  have bound : c.visible < (visible485 p).length :=
    (List.getElem?_eq_some_iff.mp loaded).1
  have view : c.visible = 0 := by omega
  have eq : d = c.decl := by simpa [only,view] using loaded
  exact ⟨only.trans (congrArg (fun a => [a]) eq),view,by simpa [view] using path⟩

theorem an_explicit_plain_root_is_elected_iff_raw_safety_and_a_single_whole_visible_candidate518
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p)) :
    (∃ c, trySelectFromActualGate518 t (readOnlyPlainStructuralGate518 t) = some c) ↔
      (¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
        AllCellsAreActualPlain518 t ∧ (visible485 p).length = 1) := by
  constructor
  · rintro ⟨c,yes⟩
    have info := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ c).mp yes
    obtain ⟨clear,all⟩ := (only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518 t).mp info.2.1
    obtain ⟨only,_,_⟩ := all_plain_election_can_only_select_when_the_original_visible_roster_is_one518 t c yes
    exact ⟨clear,all,by simp [only]⟩
  · rintro ⟨clear,all,length⟩
    obtain ⟨same,settled⟩ := a_complete_all_plain_tape_has_one_positive_for_each_actual_written_candidate518 all
    obtain ⟨c,only⟩ := List.length_eq_one_iff.mp (same.trans length)
    have gate := (only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518 t).mpr ⟨clear,all⟩
    exact ⟨c,(g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ c).mpr
      ⟨clear,gate,settled,only⟩⟩

theorem an_explicit_plain_body_keeps_its_only_original_visible_declaration_and_both_slot_indices518
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s))
    (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (b : LiteralG08Body518 p.old.state p.old.root)
    (run : readPlainOnlyElectedBody518 s read = some (c,b)) :
    visible485 p = [c.decl] ∧ c.visible = 0 ∧ rosterCell485 p 0 = some (c.raw,c.decl) := by
  obtain ⟨⟨t,_,_,pick⟩,_⟩ :=
    explicit_plain_only_body_elects_a_single_actual_source_candidate_after_every_visit518 s read c b run
  exact all_plain_election_can_only_select_when_the_original_visible_roster_is_one518 t c
    ((g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ c).mpr pick)

/-- If both authorizations independently succeed for this same complete tape,
they cannot elect different source cells. Does not convert failure or a
recursive result of one verifier into authorization by the other. -/
theorem independently_successful_plain_and_signed_routes_elect_the_same_original_cell518
    {p : FullProblem} {rows} {n : Nat} (t : ActualG08Roster518 p rows 0 (visible485 p))
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (plain signed : SelectedG08Cell518 p rows)
    (plainOK : trySelectFromActualGate518 t (readOnlyPlainStructuralGate518 t) = some plain)
    (signedOK : selectG08WithOriginalSignedReceipt518 t gd pos rel coords permit receipt = some signed) :
    plain = signed := by
  have pp := ((g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ plain).mp plainOK).2.2.2
  have ss := ((g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ signed).mp signedOK).2.2.2
  exact (List.cons.inj (pp.symm.trans ss)).1

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
