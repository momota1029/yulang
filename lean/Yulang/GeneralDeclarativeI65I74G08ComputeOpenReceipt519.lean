import Yulang.GeneralDeclarativeI65I74G08OpenPreElection519

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck AllRootSafe requestRootCheckSound)

def produceOpenSignedReceipt519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    Option (List (Fin n) × G05SignedReceipt489 n) := do
  let roots ← computedOriginalRootCertificates487 p.old.state.core pos rel
    (p.old.root.demand.arguments.map (·.lower))
  let coords := roots.map Checkpoint.which
  if coords.isEmpty then none else
    let tape ← compileOpenRoster519 p gd pos rel
        (computedOriginalPalette486 p.old.state.core pos rel) coords permit
    pure (coords,⟨roots,tape.map fun entry => (entry.authoredOrdinal,entry.packet)⟩)

theorem an_open_signed_roster_cannot_skip_or_replace_an_original_requested_root519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    {bits} (ran : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits) :
    coords ≠ [] ∧ receipt.roots.map Checkpoint.which = coords ∧
      AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords := by
  unfold readOpenSignedRoster519 at ran
  split at ran
  · rename_i seen
    obtain ⟨pre,guard⟩ := Bool.and_eq_true_iff.mp seen
    obtain ⟨notEmpty,coordsEq⟩ := Bool.and_eq_true_iff.mp pre
    have exact : receipt.roots.map Checkpoint.which = coords := of_decide_eq_true coordsEq
    exact ⟨by
      cases coords with
      | nil => simp at notEmpty
      | cons _ _ => simp,
      exact,exact ▸ requestRootCheckSound p pos rel receipt.roots guard⟩
  · cases ran

theorem an_open_signed_result_retains_every_visible_entry_in_order519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    {bits} (ran : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits) :
    bits.length = (visible485 p).length ∧
      ∀ i : Fin (visible485 p).length,
        ∃ (ord : Nat) (d : GeneralDeclarations.Declaration) (wire : PlannedCandidateWire485 n) (bit : Bool),
          OriginalRosterCell485 p i.val (ord,d) ∧
          receipt.authoredTape[i.val]? = some (ord,wire) ∧ wire.visibleOrdinal = i.val ∧
          bits[i.val]? = some (ord,bit) ∧
          ExactOpenLocal519 p gd pos rel (computedOriginalPalette486 p.old.state.core pos rel)
            coords permit Allowed ord d wire bit := by
  unfold readOpenSignedRoster519 at ran
  split at ran
  · let read := readOpenSignedLocal519 p gd pos rel (computedOriginalPalette486 p.old.state.core pos rel) coords permit
    let run : CandidateLocal (PlannedCandidateWire485 n) := fun o d w b => read o d w = some b
    have tape := (read_tape_reflects_the_actual_entire_visible_order485 p read run
      (fun _ _ _ _ => Iff.rfl) receipt.authoredTape bits).mp ran
    obtain ⟨nTape,nBits,all⟩ := whole_tape_has_exact_visible_length_and_original_slot_order485 p run tape
    have length := nTape.trans List.length_range
    refine ⟨nBits.trans List.length_range,?_⟩
    intro i
    have inside : i.val < receipt.authoredTape.length := length.symm ▸ i.isLt
    let packet := receipt.authoredTape[i.val]'inside
    have atPacket : receipt.authoredTape[i.val]? = some packet := List.getElem?_eq_getElem inside
    have atRange : (List.range (visible485 p).length)[i.val]? = some i.val := by simp [i.isLt]
    obtain ⟨d,bit,seat,localRun,out⟩ := all i.val (i.val,packet) (List.getElem?_zip_eq_some.mpr ⟨atRange,atPacket⟩)
    have exact := reading_a_signed_open_cell_proves_its_literal_roster_slot_and_independent_prefixes519
      p gd pos rel _ coords permit Allowed lawful localRun
    exact ⟨packet.1,d,packet.2,bit,seat,atPacket,
      two_visible_slots_cannot_claim_one_original_registry_ordinal485 p exact.1 seat,out,exact⟩
  · cases ran

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
