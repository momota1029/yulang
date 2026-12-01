import Yulang.GeneralDeclarativeI65I74CompleteOriginalMixedRoster506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Stream completed combinations by depth-first prefix search instead of
allocating a list of all head-wire combinations. Per-head finite catalogues
still exist, and the worst-case number of tried combinations can remain large. -/
def streamMixedWires506 (s : GeneralDeclarativeI65.State)
    (allArgs : List Capture) (allPatterns : List Pattern) :
    List Capture → List Pattern → List G06HeadWire499 →
      Option (Σ ws, VerifiedFixedMixedCapture505 s allArgs allPatterns ws)
  | [],[],rev =>
    (readFixedMixedWithoutFallback506 s allArgs allPatterns rev.reverse).map (⟨rev.reverse,·⟩)
  | a::as,p::ps,rev =>
    (originalMixedHeadAlternatives506 s a p).findSome? (fun w =>
      streamMixedWires506 s allArgs allPatterns as ps (w::rev))
  | _,_,_ => none

theorem streamed_mixed_plan_presence_equals_the_eager_reference506
    (s : GeneralDeclarativeI65.State) (as0 : List Capture) (ps0 : List Pattern)
    (as : List Capture) (ps : List Pattern) (rev : List G06HeadWire499) :
    (streamMixedWires506 s as0 ps0 as ps rev).isSome =
      (completeOriginalMixedMenu506 s as ps).any (fun tail =>
        (readFixedMixedWithoutFallback506 s as0 ps0 (rev.reverse++tail)).isSome) := by
  induction as generalizing ps rev with
  | nil =>
    cases ps with
    | nil =>
      simp only [streamMixedWires506,completeOriginalMixedMenu506,Option.isSome_map,
        List.any_cons,List.any_nil,Bool.or_false]
      exact congrArg (fun ws => (readFixedMixedWithoutFallback506 s as0 ps0 ws).isSome)
        (List.append_nil rev.reverse).symm
    | cons _ _ => rfl
  | cons a as ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [streamMixedWires506,completeOriginalMixedMenu506,List.isSome_findSome?,
        List.any_flatMap,List.any_map]
      congr 1
      funext w
      have rel (tail : List G06HeadWire499) : (w::rev).reverse ++ tail = rev.reverse ++ w::tail := by
        rw [List.reverse_cons,List.append_assoc]
        rfl
      refine (ih ps (w::rev)).trans ?_
      apply congrArg ((completeOriginalMixedMenu506 s as ps).any)
      funext tail
      exact congrArg (fun ws => (readFixedMixedWithoutFallback506 s as0 ps0 ws).isSome) (rel tail)

structure StreamingOriginalMixedChoice506 (p : FullProblem) (i ord : Nat) (d : Declaration) where
  cell : OriginalRosterCell485 p i (ord,d)
  wires : List G06HeadWire499
  witness : VerifiedFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments d.head wires

def streamOriginalMixedRoster506 (p : FullProblem) (i ord : Nat) (d : Declaration) :
    Option (StreamingOriginalMixedChoice506 p i ord d) :=
  if good : rosterCell485 p i = some (ord,d) then
    (streamMixedWires506 p.old.state.core p.old.root.demand.arguments d.head
      p.old.root.demand.arguments d.head []).map fun chosen =>
        ⟨(roster_cell_reads_exactly_its_two_original_slots485 ..).mp good,chosen.1,chosen.2⟩
  else none

/-- Exact positive DeepHead at the authentic requested tape slot and ordinal.
No head-wire menu, fuel or capture is supplied by the caller. -/
theorem streamed_original_roster_is_exact_for_the_same_existing_deep_head506
    (p : FullProblem) (i ord : Nat) (d : Declaration) :
    (streamOriginalMixedRoster506 p i ord d).isSome = true ↔
      OriginalRosterCell485 p i (ord,d) ∧
      ∃ c, All₂ (DeepHead p.old.state.core c) p.old.root.demand.arguments d.head := by
  by_cases cell : rosterCell485 p i = some (ord,d)
  · rw [streamOriginalMixedRoster506,dite_eq_left cell,Option.isSome_map,
      streamed_mixed_plan_presence_equals_the_eager_reference506,List.any_eq_true]
    constructor
    · rintro ⟨ws,present,assembled⟩
      have accepted : (readFixedMixedWithoutFallback506 p.old.state.core
          p.old.root.demand.arguments d.head ws).isSome = true := assembled
      obtain ⟨c,check⟩ := (fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506 ..).mp accepted
      exact ⟨(roster_cell_reads_exactly_its_two_original_slots485 ..).mp cell,c,
        (listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506 ..).mp ⟨ws,present,check⟩⟩
    · rintro ⟨_,c,deep⟩
      obtain ⟨ws,listed,check⟩ :=
        (listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506 ..).mpr deep
      exact ⟨ws,listed,(fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506 ..).mpr ⟨c,check⟩⟩
  · rw [streamOriginalMixedRoster506,dite_eq_right cell]
    exact ⟨fun bad => by contradiction,fun h =>
      False.elim (cell ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr h.1))⟩

theorem streamed_choice_supplies_the_original_g05_positive_at_one_slot506
    {p : FullProblem} (ledger : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (packet : StreamingOriginalMixedChoice506 p i ord d) (m : I72.Model) (fit : Fits p.old.state m) :
    LocalVerdict502 ledger i ord d .rigidMatch ∧ LocalModelEvidence502 ledger m i ord d .rigidMatch := by
  have head := the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505 packet.witness
  exact ⟨⟨packet.cell,packet.witness.capture,head⟩,
    ⟨packet.cell,packet.witness.capture,GeneralDeclarativeI65.deep_heads_sound head m fit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
