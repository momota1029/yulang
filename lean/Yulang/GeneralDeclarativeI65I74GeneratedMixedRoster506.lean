import Yulang.GeneralDeclarativeI65I74GeneratedWholeNativeMenu506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

def generatedWholeNativeWireLists506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List (List G06HeadWire499)
  | [],[] => [[]]
  | a::as,p::ps =>
    let tail := generatedWholeNativeWireLists506 s as ps
    (wholeNativeAlternatives506 s a p).flatMap fun w => tail.map (w::·)
  | _,_ => []

theorem every_generated_whole_native_list_has_only_the_stated_alternatives506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499) (listed : ws ∈ generatedWholeNativeWireLists506 s as ps) :
    ∀ w ∈ ws, WholeOrNativeWire506 w := by
  induction as generalizing ps ws with
  | nil =>
    cases ps with
    | cons _ _ => cases listed
    | nil =>
      have empty : ws = [] := List.mem_singleton.mp listed
      subst ws
      intro _ impossible
      cases impossible
  | cons a as ih =>
    cases ps with
    | nil => cases listed
    | cons p ps =>
      obtain ⟨front,seen,tailProof⟩ := List.mem_flatMap.mp listed
      obtain ⟨rest,remaining,rfl⟩ := List.mem_map.mp tailProof
      intro w h
      rcases List.mem_cons.mp h with rfl|inside
      · exact every_generated_alternative_is_whole_ordinary_or_native506 s a p _ seen
      · exact ih ps rest remaining w inside

theorem generated_lists_cover_every_old_whole_native_replay_with_the_same_capture506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (scope : ∀ w ∈ ws, WholeOrNativeWire506 w)
    (yes : checkG06MixedHeadList499 s c as ps ws = true) :
    ∃ replacement ∈ generatedWholeNativeWireLists506 s as ps,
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
        obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨v,listed,good⟩ :=
          generated_whole_native_alternatives_cover_every_old_scoped_positive506 s c a p w
            (scope w List.mem_cons_self) first
        obtain ⟨vs,remaining,passed⟩ := ih ps ws
          (fun q qmem => scope q (List.mem_cons_of_mem _ qmem)) later
        exact ⟨v::vs,List.mem_flatMap.mpr ⟨v,listed,List.mem_map.mpr ⟨vs,remaining,rfl⟩⟩,
          Bool.and_eq_true_iff.mpr ⟨good,passed⟩⟩

/-- Scan only a generated finite whole-row/native menu. Not a decision
procedure for unrestricted structural wire discovery or a language verdict. -/
def readGeneratedMixedRoster506 (p : FullProblem) (i ord : Nat) (d : Declaration) :
    Option (OriginalMixedMenuChoice506 p i ord d
      (generatedWholeNativeWireLists506 p.old.state.core p.old.root.demand.arguments d.head)) :=
  readOriginalMixedMenuAt506 p i ord d
    (generatedWholeNativeWireLists506 p.old.state.core p.old.root.demand.arguments d.head)

theorem generated_mixed_roster_is_exact_for_the_old_whole_native_fragment506
    (p : FullProblem) (i ord : Nat) (d : Declaration) :
    (readGeneratedMixedRoster506 p i ord d).isSome = true ↔
      OriginalRosterCell485 p i (ord,d) ∧
      ∃ ws c, (∀ w ∈ ws, WholeOrNativeWire506 w) ∧
        checkG06MixedHeadList499 p.old.state.core c p.old.root.demand.arguments d.head ws = true := by
  rw [readGeneratedMixedRoster506,original_roster_mixed_menu_is_exact_for_the_original_cell_and_listed_wires506]
  constructor
  · rintro ⟨atCell,ws,listed,c,good⟩
    exact ⟨atCell,ws,c,every_generated_whole_native_list_has_only_the_stated_alternatives506
      p.old.state.core p.old.root.demand.arguments d.head ws listed,good⟩
  · rintro ⟨atCell,ws,c,scope,good⟩
    obtain ⟨new,seen,passed⟩ := generated_lists_cover_every_old_whole_native_replay_with_the_same_capture506
      p.old.state.core c p.old.root.demand.arguments d.head ws scope good
    exact ⟨atCell,new,seen,c,passed⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
