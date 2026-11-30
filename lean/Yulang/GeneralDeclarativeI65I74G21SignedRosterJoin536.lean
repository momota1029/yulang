import Yulang.GeneralDeclarativeI65I74G21RosterWitnessInvariance536
import Yulang.GeneralDeclarativeI65I74G10SignedElection524

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65.I72.MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarativeI65.I72.CandidateTape485
open GeneralDeclarativeI65.I72.OriginalElection524
open GeneralDeclarativePriority321 (RootRecurs)

theorem projected_and_independently_signed_rosters_never_use_different_candidate_slots536
    {p : FullProblem} {ws out} {recurs : Nat → Prop} {bits : List (Nat × Bool)}
    (checked : readProjectedRoster536 p ws = some out)
    (signed : G05ExactSignedRoster489 p recurs bits) :
    out.map ProjectedSeat536.rawIndex = bits.map Prod.fst := by
  obtain ⟨wl,ol⟩ := successful_projection_preserves_the_entire_visible_roster_length536 checked
  apply List.ext_getElem?
  intro j
  by_cases inside : j < (visible485 p).length
  · let i : Fin (visible485 p).length := ⟨j,inside⟩
    obtain ⟨ord,d,flag,cell,inBits,_⟩ := signed.2 i
    have wlt : j < ws.length := wl.symm ▸ inside
    have olt : j < out.length := ol.symm ▸ inside
    have w : ws[j]? = some ws[j] := List.getElem?_eq_getElem wlt
    have o : out[j]? = some out[j] := List.getElem?_eq_getElem olt
    have exact := every_projected_roster_row_points_to_its_actual_uncompressed_source536 checked i w o
    have same := Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr exact.2.2.2.1).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell))
    change bits[j]? = some (ord,flag) at inBits
    simp [List.getElem?_map,o,inBits]
    exact congrArg Prod.fst same
  · suffices h : out[j]? = none ∧ bits[j]? = none by
      simp [List.getElem?_map,h.1,h.2]
    exact ⟨List.getElem?_eq_none (by simpa only [ol] using Nat.le_of_not_gt inside),
      List.getElem?_eq_none (by simpa only [signed.1] using Nat.le_of_not_gt inside)⟩

/-- A reuse theorem, not a new signed-geometry producer or a change to
priority. The independent signed coverage and typed marks are still needed. -/
theorem exact_native_source_roster_can_reuse_the_existing_signed_election_contract536
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    {ws native} (checked : readProjectedRoster536 p ws = some native)
    {recurs : Nat → Prop} {bits : List (Nat × Bool)}
    (signed : G05ExactSignedRoster489 p recurs bits) (selected : Seat524) :
    electOriginalSeat524 read (some (gate485 bits)) = some selected ↔
      ∃ marks, OriginalMarks524 read 0 (visible485 p) marks ∧
        marks.map (·.seat.raw) = native.map ProjectedSeat536.rawIndex ∧
        ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
        (∀ i : Fin (visible485 p).length, ¬recurs i.val) ∧
        (∀ row ∈ marks, row.mark ≠ .deferred) ∧
        (marks.filter (·.mark == .matched)).map (·.seat) = [selected] := by
  rw [original_election_is_exactly_unique_matched_seat_of_complete_independent_list524]
  have nativeOrder := projected_and_independently_signed_rosters_never_use_different_candidate_slots536
    checked signed
  constructor
  · rintro ⟨marks,source,root,gate,noWait,one⟩
    have ord := original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524 source signed
    have safe : gate485 bits = .allSafe (bits.map Prod.fst) := by
      simpa only [ord,Option.some.injEq] using gate
    exact ⟨marks,source,ord.trans nativeOrder.symm,root,
      (exact_signed_gate_is_all_safe_iff_no_independent_return_in_any_physical_seat524 signed).mp safe,noWait,one⟩
  · rintro ⟨marks,source,_,root,noRec,noWait,one⟩
    have ord := original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524 source signed
    have safe :=
      (exact_signed_gate_is_all_safe_iff_no_independent_return_in_any_physical_seat524 signed).mpr noRec
    exact ⟨marks,source,root,by simp only [safe,ord],noWait,one⟩

end Yulang.G21OriginalKind535
