import Yulang.GeneralDeclarativeI65I74G08OpenRosterRecheck519
import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519

set_option maxHeartbeats 34000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck)

private theorem planned_open_roster_packets_replay_source_ordinal_by_source_ordinal519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool) (slots : List Nat)
    {compiled : List (ComputedOriginalCandidate486 n)}
    (made : slots.mapM (compileOpenCandidate519 p gd pos rel palette coords allow) = some compiled) :
    ∃ bits, replaySlots485 p (readOpenSignedLocal519 p gd pos rel palette coords allow)
      slots (compiled.map fun entry => (entry.authoredOrdinal,entry.packet)) = some bits := by
  induction slots generalizing compiled with
  | nil =>
    cases Option.some.inj made
    exact ⟨[],rfl⟩
  | cons i rest ih =>
    simp only [List.mapM_cons] at made
    cases one : compileOpenCandidate519 p gd pos rel palette coords allow i with
    | none => simp [one,bind,Option.bind] at made
    | some c =>
      cases many : rest.mapM (compileOpenCandidate519 p gd pos rel palette coords allow) with
      | none => simp [one,many,bind,Option.bind] at made
      | some cs =>
        have list : c::cs = compiled := Option.some.inj (by simpa [one,many,bind,Option.bind] using made)
        subst compiled
        obtain ⟨d,bit,original,_,oneRead⟩ := each_compiled_open_candidate_checked_against_its_original_request_returns_one_signed_bit519
          p gd pos rel palette complete coords allow i c one
        obtain ⟨bits,restRead⟩ := ih many
        have seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original
        refine ⟨(c.authoredOrdinal,bit)::bits,?_⟩
        simp [replaySlots485,seat,oneRead,restRead,Option.bind]

theorem any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    {coords : List (Fin n)} {receipt : G05SignedReceipt489 n}
    (made : produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt)) :
    ∃ bits, readOpenSignedRoster519 p gd pos rel coords allow receipt = some bits := by
  obtain ⟨roots,computed,finish⟩ := Option.bind_eq_some_iff.mp made
  by_cases blank : (roots.map Checkpoint.which).isEmpty = true
  · simp [blank] at finish
  · have nonempty : (roots.map Checkpoint.which).isEmpty = false := Bool.eq_false_iff.mpr blank
    simp only [nonempty,Bool.false_eq_true,ite_false] at finish
    obtain ⟨rows,plan,ending⟩ := Option.bind_eq_some_iff.mp finish
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ending)
    have rootOK : requestRootCheck p pos rel roots = true :=
      computed_original_roots_pass_unmodified_ordered_request_root_check487
        _ _ _ _ _ computed
    obtain ⟨bits,check⟩ := planned_open_roster_packets_replay_source_ordinal_by_source_ordinal519 p gd pos rel
      (computedOriginalPalette486 p.old.state.core pos rel)
      (real_existing_graph_finitely_computes_its_verified_optional_palette486 p.old.state.core pos rel)
      (roots.map Checkpoint.which) allow (List.range (visible485 p).length) plan
    exact ⟨bits,by simpa [readOpenSignedRoster519,nonempty,rootOK,readTape485] using check⟩

theorem produced_open_receipts_are_certificate_independent_for_the_same_original_indexed_return519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Authorized o k)
    {coords : List (Fin n)} {receipt replacement : G05SignedReceipt489 n} {bits : List (Nat × Bool)}
    (made : produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt))
    (other : readOpenSignedRoster519 p gd pos rel coords allow replacement = some bits) :
    readOpenSignedRoster519 p gd pos rel coords allow receipt = some bits := by
  obtain ⟨signs,original⟩ := any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519 p gd pos rel allow made
  have author := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow receipt Authorized law original
  have alternate := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow replacement Authorized law other
  rw [exact_g05_signed_roster_is_unique_in_original_order489 author alternate] at original
  exact original

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
