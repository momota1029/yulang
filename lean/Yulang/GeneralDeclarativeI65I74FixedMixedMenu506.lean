import Yulang.GeneralDeclarativeI65I74FixedMixedNoFallback506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

structure FixedMixedMenuChoice506 (s : GeneralDeclarativeI65.State) (as : List Capture)
    (ps : List Pattern) (menu : List (List G06HeadWire499)) where
  wires : List G06HeadWire499
  listed : wires ∈ menu
  witness : VerifiedFixedMixedCapture505 s as ps wires

/-- Exact over this list of supplied old wires; no candidate-rank meaning. -/
def readFixedMixedInMenu506 (s : GeneralDeclarativeI65.State) (as : List Capture)
    (ps : List Pattern) :
    (menu : List (List G06HeadWire499)) → Option (FixedMixedMenuChoice506 s as ps menu)
  | [] => none
  | w::ws =>
    match readFixedMixedWithoutFallback506 s as ps w with
    | some found => some ⟨w,List.mem_cons_self,found⟩
    | none => (readFixedMixedInMenu506 s as ps ws).map fun other =>
        ⟨other.wires,List.mem_cons_of_mem w other.listed,other.witness⟩

theorem fixed_mixed_menu_reads_exactly_one_feasible_list_from_the_supplied_menu506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (menu : List (List G06HeadWire499)) :
    (readFixedMixedInMenu506 s as ps menu).isSome = true ↔
      ∃ ws ∈ menu, ∃ c, checkG06MixedHeadList499 s c as ps ws = true := by
  constructor
  · intro yes
    cases read : readFixedMixedInMenu506 s as ps menu with
    | none => simp [read] at yes
    | some result => exact ⟨result.wires,result.listed,result.witness.capture,result.witness.passed⟩
  · induction menu with
    | nil => rintro ⟨_,bad,_⟩; cases bad
    | cons first later ih =>
      rintro ⟨ws,listed,c,accepted⟩
      cases head : readFixedMixedWithoutFallback506 s as ps first with
      | some result => simp [readFixedMixedInMenu506,head]
      | none =>
        have rest : ws ∈ later := by
          refine (List.mem_cons.mp listed).resolve_left ?_
          intro same
          subst ws
          have yes := (fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506
            s as ps first).mpr ⟨c,accepted⟩
          simp [head] at yes
        have actual := ih ⟨ws,rest,c,accepted⟩
        simpa [readFixedMixedInMenu506,head] using actual

structure OriginalMixedMenuChoice506 (p : FullProblem) (i ord : Nat) (d : Declaration)
    (menu : List (List G06HeadWire499)) where
  cell : OriginalRosterCell485 p i (ord,d)
  choice : FixedMixedMenuChoice506 p.old.state.core p.old.root.demand.arguments d.head menu

def readOriginalMixedMenuAt506 (p : FullProblem) (i ord : Nat) (d : Declaration)
    (menu : List (List G06HeadWire499)) : Option (OriginalMixedMenuChoice506 p i ord d menu) :=
  if backed : rosterCell485 p i = some (ord,d) then
    (readFixedMixedInMenu506 p.old.state.core p.old.root.demand.arguments d.head menu).map fun selected =>
      ⟨(roster_cell_reads_exactly_its_two_original_slots485 ..).1 backed,selected⟩
  else none

theorem original_roster_mixed_menu_is_exact_for_the_original_cell_and_listed_wires506
    (p : FullProblem) (i ord : Nat) (d : Declaration) (menu : List (List G06HeadWire499)) :
    (readOriginalMixedMenuAt506 p i ord d menu).isSome = true ↔
      OriginalRosterCell485 p i (ord,d) ∧ ∃ ws ∈ menu, ∃ c,
        checkG06MixedHeadList499 p.old.state.core c p.old.root.demand.arguments d.head ws = true := by
  by_cases original : rosterCell485 p i = some (ord,d)
  · rw [readOriginalMixedMenuAt506,dite_eq_left original,Option.isSome_map]
    rw [fixed_mixed_menu_reads_exactly_one_feasible_list_from_the_supplied_menu506]
    exact ⟨fun good => ⟨(roster_cell_reads_exactly_its_two_original_slots485 ..).1 original,good⟩,
      fun h => h.2⟩
  · rw [readOriginalMixedMenuAt506,dite_eq_right original]
    constructor
    · intro bad; contradiction
    · intro has
      exact False.elim (original ((roster_cell_reads_exactly_its_two_original_slots485 ..).2 has.1))

theorem accepted_original_mixed_menu_has_original_deep_head_at_its_exact_roster_slot506
    {p : FullProblem} {i ord : Nat} {d : Declaration} {menu : List (List G06HeadWire499)}
    (packet : OriginalMixedMenuChoice506 p i ord d menu) :
    OriginalRosterCell485 p i (ord,d) ∧
      All₂ (DeepHead p.old.state.core packet.choice.witness.capture) p.old.root.demand.arguments d.head :=
  ⟨packet.cell,the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505 packet.choice.witness⟩

theorem accepted_original_mixed_menu_supplies_old_g05_at_its_exact_roster_slot506
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    {menu : List (List G06HeadWire499)}
    (yes : (readOriginalMixedMenuAt506 p i ord d menu).isSome = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    LocalVerdict502 s i ord d .rigidMatch ∧ LocalModelEvidence502 s m i ord d .rigidMatch := by
  cases read : readOriginalMixedMenuAt506 p i ord d menu with
  | none => simp [read] at yes
  | some packet =>
    obtain ⟨cell,proof⟩ := accepted_original_mixed_menu_has_original_deep_head_at_its_exact_roster_slot506 packet
    exact ⟨⟨cell,packet.choice.witness.capture,proof⟩,
      ⟨cell,packet.choice.witness.capture,GeneralDeclarativeI65.deep_heads_sound proof m fit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
