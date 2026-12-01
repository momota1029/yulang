import Yulang.GeneralDeclarativeI65I74G21ProjectedRoster536
import Yulang.GeneralDeclarativeI65I74G21AutomaticTapeReplay536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.CandidateTape485

def discoverSeat536 (p : FullProblem) (i : Nat) : Option ProjectionSeatWire536 := do
  let (raw,_) ← rosterCell485 p i
  let ds ← discoverEveryInput536 p.old.state.core p.old.root i
  pure ⟨i,raw,ds.map DiscoveredProjection536.cell⟩

def discoverRoster536 (p : FullProblem) : Option (List ProjectionSeatWire536) :=
  (List.range (visible485 p).length).mapM (discoverSeat536 p)

theorem automatically_produced_candidate_has_actual_roster_and_replays536 {p i w}
    (emitted : discoverSeat536 p i = some w) :
    ∃ out, readProjectedSeat536 p i w = some out ∧
      OriginalRosterCell485 p i (out.rawIndex,out.declaration) := by
  obtain ⟨sd,roster,run⟩ := Option.bind_eq_some_iff.mp emitted
  rcases sd with ⟨raw,decl⟩
  obtain ⟨rows,made,same⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj same
  refine ⟨⟨i,raw,decl,rows.map DiscoveredProjection536.code⟩,?_,?_⟩
  · simp [readProjectedSeat536,roster,generated_original_tape_replays_without_a_supplied_origin_cert536 made]
  · exact (roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster

private theorem every_automatic_seat_replays536 {p indices ws}
    (h : indices.mapM (discoverSeat536 p) = some ws) :
    ∃ out, readProjectedRows536 p indices ws = some out := by
  induction indices generalizing ws with
  | nil =>
    cases Option.some.inj h
    exact ⟨[],rfl⟩
  | cons i is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨w,produced,later⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨other,otherProduced,same⟩ := Option.bind_eq_some_iff.mp later
    cases Option.some.inj same
    obtain ⟨out,read,_⟩ := automatically_produced_candidate_has_actual_roster_and_replays536 produced
    obtain ⟨tail,tailRead⟩ := ih otherProduced
    exact ⟨out::tail,by simp [readProjectedRows536,read,tailRead]⟩

theorem the_automatic_roster_cannot_skip_an_original_candidate536 {p ws}
    (h : discoverRoster536 p = some ws) :
    ∃ out, readProjectedRoster536 p ws = some out ∧ ws.length = (visible485 p).length := by
  obtain ⟨out,checked⟩ := every_automatic_seat_replays536 h
  exact ⟨out,checked,(successful_projection_preserves_the_entire_visible_roster_length536 checked).1⟩

private theorem for_each_seat_choose536 {p : FullProblem} {slots : List Nat}
    (possible : ∀ i ∈ slots, ∃ w, discoverSeat536 p i = some w) :
    ∃ ws, slots.mapM (discoverSeat536 p) = some ws := by
  induction slots with
  | nil => exact ⟨[],rfl⟩
  | cons i is ih =>
    obtain ⟨w,head⟩ := possible i (List.mem_cons_self ..)
    obtain ⟨rest,tail⟩ := ih (fun j h => possible j (List.mem_cons_of_mem _ h))
    exact ⟨w::rest,by simp [List.mapM_cons,head,tail]⟩

private theorem any_emitted_roster_has_each_seat536 {p : FullProblem} {slots : List Nat} {ws}
    (ran : slots.mapM (discoverSeat536 p) = some ws) :
    ∀ i ∈ slots, ∃ w, discoverSeat536 p i = some w := by
  induction slots generalizing ws with
  | nil => simp
  | cons s ss ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨h,actualRight,res⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨r,rest,_⟩ := Option.bind_eq_some_iff.mp res
    intro i inside
    rcases List.mem_cons.mp inside with found|later
    · exact ⟨h,found.symm ▸ actualRight⟩
    · exact ih rest i later

theorem automatic_whole_roster_exists_exactly_when_all_original_flat_source_is_available536
    (p : FullProblem) :
    (∃ ws, discoverRoster536 p = some ws) ↔
    ∀ i : Fin (visible485 p).length,
      EveryArgumentHasFlatSource536 p.old.state.core p.old.root i.val := by
  constructor
  · rintro ⟨ws,ran⟩ i
    obtain ⟨w,got⟩ := any_emitted_roster_has_each_seat536 ran i.val (List.mem_range.mpr i.isLt)
    obtain ⟨sd,_,rest⟩ := Option.bind_eq_some_iff.mp got
    rcases sd with ⟨raw,decl⟩
    obtain ⟨ds,read,_⟩ := Option.bind_eq_some_iff.mp rest
    exact every_argument_discovery_exists_iff_the_original_scoped_source_is_complete536.mp ⟨ds,read⟩
  · intro all
    apply for_each_seat_choose536
    intro i inList
    let pos : Fin (visible485 p).length := ⟨i,List.mem_range.mp inList⟩
    obtain ⟨⟨raw,decl⟩,got⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p pos
    obtain ⟨rows,replay⟩ := (every_argument_discovery_exists_iff_the_original_scoped_source_is_complete536).mpr
      (all pos)
    refine ⟨⟨i,raw,rows.map DiscoveredProjection536.cell⟩,?_⟩
    have found : rosterCell485 p i = some (raw,decl) := got
    have read : discoverEveryInput536 p.old.state.core p.old.root i = some rows := replay
    simp [discoverSeat536,found,read]

end Yulang.G21OriginalKind535
