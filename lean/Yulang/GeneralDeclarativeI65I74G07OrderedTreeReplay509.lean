import Yulang.GeneralDeclarativeI65I74G07CheckPreparedSelected509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)

abbrev ActualEventCell509 (p : FullProblem) (q : I72.Request) :=
  Σ e : Event p.old.state q, SelectedEvent508 (p := p) e

/-- These receipts come from an independent source candidate catalogue.
The Nat-valued wire cannot create a well-typed event. -/
abbrev ReadActualEvents509 (p : FullProblem) := (q : I72.Request) → Nat → Option (ActualEventCell509 p q)

mutual
inductive TreeCode509 where
  | node (cell : Nat) (kids : ForestCode509)
inductive ForestCode509 where
  | nil
  | cons (hd : TreeCode509) (tl : ForestCode509)
end

abbrev BuiltTree509 (p : FullProblem) (q : I72.Request) :=
  Σ d : Dictionary, OriginalSelectedTree508 p q d
abbrev BuiltForest509 (p : FullProblem) (qs : List I72.Request) :=
  Σ ds : List Dictionary, OriginalSelectedForest508 p qs ds

mutual
def replayOriginalTree509 {p : FullProblem} (read : ReadActualEvents509 p)
    (q : I72.Request) : TreeCode509 → Option (BuiltTree509 p q)
  | .node index kids => do
    let ⟨e,picked⟩ ← read q index
    let ⟨ds,forest⟩ ← replayOriginalForest509 read e.kids kids
    pure ⟨.node e.frame.decl.id ds,.node e picked forest⟩

def replayOriginalForest509 {p : FullProblem} (read : ReadActualEvents509 p)
    (qs : List I72.Request) : ForestCode509 → Option (BuiltForest509 p qs)
  | .nil => match qs with
    | [] => some ⟨[],.nil⟩
    | _::_ => none
  | .cons h r => match qs with
    | [] => none
    | q::rest => do
      let ⟨d,t⟩ ← replayOriginalTree509 read q h
      let ⟨ds,ts⟩ ← replayOriginalForest509 read rest r
      pure ⟨d::ds,.cons t ts⟩
end

mutual
def OriginalTreeAddressed509 {p q d} (read : ReadActualEvents509 p) :
    OriginalSelectedTree508 p q d → Prop
  | .node e selected kids => (∃ i, read q i = some ⟨e,selected⟩) ∧ OriginalForestAddressed509 read kids

def OriginalForestAddressed509 {p qs ds} (read : ReadActualEvents509 p) :
    OriginalSelectedForest508 p qs ds → Prop
  | .nil => True
  | .cons a b => OriginalTreeAddressed509 read a ∧ OriginalForestAddressed509 read b
end

mutual
theorem every_addressed_tree_replays_its_original_event_order509 {p q d}
    (read : ReadActualEvents509 p) (t : OriginalSelectedTree508 p q d)
    (addressed : OriginalTreeAddressed509 read t) :
    ∃ w, replayOriginalTree509 read q w = some ⟨d,t⟩ := by
  cases t with
  | node e selected kids =>
    obtain ⟨slot,stored⟩ := addressed.1
    obtain ⟨tail,found⟩ := every_addressed_forest_replays_its_original_event_order509 read kids addressed.2
    exact ⟨.node slot tail,by simp [replayOriginalTree509,stored,found]⟩

theorem every_addressed_forest_replays_its_original_event_order509 {p qs ds}
    (read : ReadActualEvents509 p) (t : OriginalSelectedForest508 p qs ds)
    (addressed : OriginalForestAddressed509 read t) :
    ∃ w, replayOriginalForest509 read qs w = some ⟨ds,t⟩ := by
  cases t with
  | nil => exact ⟨.nil,rfl⟩
  | cons a b =>
    obtain ⟨hd,h⟩ := every_addressed_tree_replays_its_original_event_order509 read a addressed.1
    obtain ⟨tl,r⟩ := every_addressed_forest_replays_its_original_event_order509 read b addressed.2
    exact ⟨.cons hd tl,by simp [replayOriginalForest509,h,r]⟩
end

mutual
theorem a_replayed_tree_uses_only_exact_catalogue_events509 {p : FullProblem}
    (read : ReadActualEvents509 p) (q : I72.Request) (w : TreeCode509)
    (t : BuiltTree509 p q) (found : replayOriginalTree509 read q w = some t) :
    OriginalTreeAddressed509 read t.2 := by
  cases w with
  | node slot kids =>
    obtain ⟨⟨e,selected⟩,atSlot,child⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨ds,originalKids⟩,atKids,same⟩ := Option.bind_eq_some_iff.mp child
    have aligned := Option.some.inj same
    subst t
    exact ⟨⟨slot,atSlot⟩,a_replayed_forest_uses_only_exact_catalogue_events509 read e.kids kids
      ⟨ds,originalKids⟩ atKids⟩

theorem a_replayed_forest_uses_only_exact_catalogue_events509 {p : FullProblem}
    (read : ReadActualEvents509 p) (qs : List I72.Request) (w : ForestCode509)
    (t : BuiltForest509 p qs) (found : replayOriginalForest509 read qs w = some t) :
    OriginalForestAddressed509 read t.2 := by
  cases w with
  | nil =>
    cases qs with
    | nil =>
      have aligned := Option.some.inj found
      subst t
      exact True.intro
    | cons => contradiction
  | cons hd tl =>
    cases qs with
    | nil => contradiction
    | cons q children =>
      obtain ⟨⟨d,t1⟩,h1,more⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨ds,t2⟩,h2,same⟩ := Option.bind_eq_some_iff.mp more
      have aligned := Option.some.inj same
      subst t
      exact ⟨a_replayed_tree_uses_only_exact_catalogue_events509 read q hd ⟨d,t1⟩ h1,
        a_replayed_forest_uses_only_exact_catalogue_events509 read children tl ⟨ds,t2⟩ h2⟩
end

theorem wire_replay_exists_exactly_for_the_original_catalogue_tree509 {p q d}
    (read : ReadActualEvents509 p) (t : OriginalSelectedTree508 p q d) :
    (∃ w, replayOriginalTree509 read q w = some ⟨d,t⟩) ↔ OriginalTreeAddressed509 read t :=
  ⟨fun ⟨w,h⟩ => a_replayed_tree_uses_only_exact_catalogue_events509 read q w ⟨d,t⟩ h,
   every_addressed_tree_replays_its_original_event_order509 read t⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
