import Yulang.GeneralDeclarativeI65I74CompletedMixedPositiveInterfaces506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 visible485
  roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

structure OriginalPositiveTapeCell506 (p : FullProblem) (i : Nat) where
  ordinal : Nat
  declaration : Declaration
  packet : StreamingOriginalMixedChoice506 p i ordinal declaration

def readOriginalPositiveTapeCell506 (p : FullProblem) (i : Nat) :
    Option (OriginalPositiveTapeCell506 p i) := do
  let (ordinal,d) ← rosterCell485 p i
  let witness ← streamOriginalMixedRoster506 p i ordinal d
  pure ⟨ordinal,d,witness⟩

/-- This is only a view of positive old head evidence, not a candidate status
tape: no positive does not distinguish mismatch or unknown. -/
def originalPositiveHeadView506 (p : FullProblem) : List (Nat × Bool) :=
  (List.range (visible485 p).length).map fun i => (i,(readOriginalPositiveTapeCell506 p i).isSome)

theorem original_positive_tape_cell_is_exact_for_old_match_existence506
    {p : FullProblem} (ledger : SourceLedger502 p) (i : Nat) :
    (readOriginalPositiveTapeCell506 p i).isSome = true ↔
      ∃ ordinal d, LocalVerdict502 ledger i ordinal d .rigidMatch := by
  constructor
  · intro existsPacket
    cases row : readOriginalPositiveTapeCell506 p i with
    | none => simp [row] at existsPacket
    | some certificate =>
      let x := certificate.packet
      exact ⟨certificate.ordinal,certificate.declaration,x.cell,x.witness.capture,
        the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505 x.witness⟩
  · rintro ⟨ordinal,d,positive⟩
    have onTape := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr positive.1
    have selected := (complete_mixed_stream_is_exact_for_the_old_positive_source_verdict506
      ledger i ordinal d).mpr positive
    cases answer : streamOriginalMixedRoster506 p i ordinal d with
    | none => simp [answer] at selected
    | some packet => simp [readOriginalPositiveTapeCell506,onTape,answer,Bind.bind,Option.bind]

theorem positive_head_view_keeps_its_original_visible_length_and_all_indices506
    (p : FullProblem) :
    (originalPositiveHeadView506 p).length = (visible485 p).length ∧
      (originalPositiveHeadView506 p).map Prod.fst = List.range (visible485 p).length := by
  refine ⟨by simp [originalPositiveHeadView506],?_⟩
  simp [originalPositiveHeadView506,List.map_map,Function.comp_def]

theorem exact_positive_view_bit_at_each_actual_index506
    {p : FullProblem} (ledger : SourceLedger502 p) (i : Nat)
    (visible : i < (visible485 p).length) :
    (originalPositiveHeadView506 p)[i]? = some (i,true) ↔
      ∃ ordinal d, LocalVerdict502 ledger i ordinal d .rigidMatch := by
  rw [←original_positive_tape_cell_is_exact_for_old_match_existence506 ledger i]
  rw [originalPositiveHeadView506,List.getElem?_map,List.getElem?_range visible]
  simp

theorem positive_head_view_absence_carries_only_no_old_positive506
    {p : FullProblem} (ledger : SourceLedger502 p) (i : Nat)
    (visible : i < (visible485 p).length) :
    (originalPositiveHeadView506 p)[i]? = some (i,false) ↔
      ¬ ∃ ordinal d, LocalVerdict502 ledger i ordinal d .rigidMatch := by
  rw [←original_positive_tape_cell_is_exact_for_old_match_existence506 ledger i]
  rw [originalPositiveHeadView506,List.getElem?_map,List.getElem?_range visible]
  simp

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
