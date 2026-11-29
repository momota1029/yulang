import Yulang.GeneralDeclarativeI65I74CompleteOriginalHeadAlternatives506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

def completeOriginalMixedMenu506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List (List G06HeadWire499)
  | [],[] => [[]]
  | a::as,p::ps =>
    let tail := completeOriginalMixedMenu506 s as ps
    (originalMixedHeadAlternatives506 s a p).flatMap fun w => tail.map (w::·)
  | _,_ => []

theorem complete_menu_covers_every_accepted_old_wire_list_at_its_capture506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (yes : checkG06MixedHeadList499 s c as ps ws = true) :
    ∃ replacement ∈ completeOriginalMixedMenu506 s as ps,
      checkG06MixedHeadList499 s c as ps replacement = true := by
  induction as generalizing ps ws with
  | nil =>
    cases ps <;> cases ws <;> try contradiction
    exact ⟨[],List.mem_cons_self,rfl⟩
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨v,vSeen,vYes⟩ := original_mixed_alternatives_cover_every_successful_old_head_wire506
          s c a p w head
        obtain ⟨vs,vsSeen,vsYes⟩ := ih ps ws tail
        exact ⟨v::vs,List.mem_flatMap.mpr ⟨v,vSeen,List.mem_map.mpr ⟨vs,vsSeen,rfl⟩⟩,
          Bool.and_eq_true_iff.mpr ⟨vYes,vsYes⟩⟩

/-- Finite proof discovery is complete for the existing positive DeepHead
judgment. This is separate from bodies, where clauses, unknown or clash. -/
theorem listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) :
    (∃ ws ∈ completeOriginalMixedMenu506 s as ps,
        checkG06MixedHeadList499 s c as ps ws = true) ↔ All₂ (DeepHead s c) as ps := by
  constructor
  · rintro ⟨ws,_,accepted⟩
    exact (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mp ⟨ws,accepted⟩
  · intro original
    obtain ⟨ws,accepted⟩ := (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mpr original
    exact complete_menu_covers_every_accepted_old_wire_list_at_its_capture506 s c as ps ws accepted

def readCompleteOriginalMixedRoster506 (p : FullProblem) (i ord : Nat) (d : Declaration) :
    Option (OriginalMixedMenuChoice506 p i ord d
      (completeOriginalMixedMenu506 p.old.state.core p.old.root.demand.arguments d.head)) :=
  readOriginalMixedMenuAt506 p i ord d
    (completeOriginalMixedMenu506 p.old.state.core p.old.root.demand.arguments d.head)

/-- Exact over all old positive head evidence at that original roster cell.
No supplied wire, capture, fuel, or additional local rule premise. -/
theorem original_mixed_roster_is_exact_for_old_positive_deep_head506
    (p : FullProblem) (i ord : Nat) (d : Declaration) :
    (readCompleteOriginalMixedRoster506 p i ord d).isSome = true ↔
      OriginalRosterCell485 p i (ord,d) ∧
      ∃ c, All₂ (DeepHead p.old.state.core c) p.old.root.demand.arguments d.head := by
  rw [readCompleteOriginalMixedRoster506,
    original_roster_mixed_menu_is_exact_for_the_original_cell_and_listed_wires506]
  constructor
  · rintro ⟨cell,ws,listed,c,yes⟩
    exact ⟨cell,c,(listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506 ..).mp
      ⟨ws,listed,yes⟩⟩
  · rintro ⟨cell,c,head⟩
    obtain ⟨ws,listed,yes⟩ :=
      (listed_mixed_wire_for_an_original_capture_iff_its_actual_deep_head506 ..).mpr head
    exact ⟨cell,ws,listed,c,yes⟩

theorem complete_original_mixed_roster_supplies_existing_positive_g05_evidence506
    {p : FullProblem} (ledger : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (yes : (readCompleteOriginalMixedRoster506 p i ord d).isSome = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    LocalVerdict502 ledger i ord d .rigidMatch ∧ LocalModelEvidence502 ledger m i ord d .rigidMatch :=
  accepted_original_mixed_menu_supplies_old_g05_at_its_exact_roster_slot506 ledger yes m fit

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
