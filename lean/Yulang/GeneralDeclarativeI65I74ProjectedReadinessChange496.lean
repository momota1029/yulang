import Yulang.GeneralDeclarativeI65I74ComputedUnknownReceipt496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Tag Alias Knows constructorTag alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)

def NewlyUsableAlias496 {s : State} {old now : Table} (right : Attached s now)
    (a b : Nat) : Prop :=
  ∃ x y, (⟨x,.variable y⟩ : Equation) ∈ visible now ∧
    (⟨x,.variable y⟩ : Equation) ∉ visible old ∧
    ((Alias (restriction (support right)) a x ∧ Alias (restriction (support right)) y b) ∨
     (Alias (restriction (support right)) a y ∧ Alias (restriction (support right)) x b))

theorem newly_usable_alias_extends_left496 {s : State} {old now : Table}
    {right : Attached s now} {a b c : Nat} (prefixAlias : Alias (restriction (support right)) a b)
    (changeWitness : NewlyUsableAlias496 (old := old) right b c) :
    NewlyUsableAlias496 (old := old) right a c := by
  obtain ⟨x,y,current,prior,path⟩ := changeWitness
  refine ⟨x,y,current,prior,?_⟩
  exact path.elim (fun ⟨e,f⟩ => .inl ⟨.trans prefixAlias e,f⟩)
    (fun ⟨e,f⟩ => .inr ⟨.trans prefixAlias e,f⟩)

theorem newly_usable_alias_extends_right496 {s : State} {old now : Table}
    {right : Attached s now} {a b c : Nat} (suffixAlias : Alias (restriction (support right)) b c)
    (changeWitness : NewlyUsableAlias496 (old := old) right a b) :
    NewlyUsableAlias496 (old := old) right a c := by
  obtain ⟨x,y,current,prior,path⟩ := changeWitness
  refine ⟨x,y,current,prior,?_⟩
  exact path.elim (fun ⟨e,f⟩ => .inl ⟨e,.trans f suffixAlias⟩)
    (fun ⟨e,f⟩ => .inr ⟨e,.trans f suffixAlias⟩)

theorem a_projected_alias_is_old_or_has_a_new_actual_step496 {s : State} {old now : Table}
    (left : Attached s old) (right : Attached s now) {a b : Nat}
    (route : Alias (restriction (support right)) a b) :
    Alias (restriction (support left)) a b ∨ NewlyUsableAlias496 (old := old) right a b := by
  induction route with
  | bounds lo hi => exact .inl (.bounds lo hi)
  | @forward a b edge =>
    have current := (visible_iff right _).mp edge
    by_cases previous : (⟨a,.variable b⟩ : Equation) ∈ visible old
    · exact .inl (.forward ((visible_iff left _).mpr previous))
    · exact .inr ⟨a,b,current,previous,.inl ⟨alias_refl _,alias_refl _⟩⟩
  | @backward a b edge =>
    have current := (visible_iff right _).mp edge
    by_cases previous : (⟨a,.variable b⟩ : Equation) ∈ visible old
    · exact .inl (.backward ((visible_iff left _).mpr previous))
    · exact .inr ⟨a,b,current,previous,.inr ⟨alias_refl _,alias_refl _⟩⟩
  | trans first last base step =>
    rcases base with yes|newFirst
    · rcases step with kept|newLast
      · exact .inl (.trans yes kept)
      · exact .inr (newly_usable_alias_extends_left496 first newLast)
    · exact .inr (newly_usable_alias_extends_right496 last newFirst)

def ProjectedConstructorChange496 {s : State} {old now : Table}
    (right : Attached s now) (site : Nat) (tag : Tag) : Prop :=
  ∃ row : Equation, row ∈ visible now ∧ constructorTag row.right = some tag ∧
    Alias (restriction (support right)) site row.left ∧
    (row ∉ visible old ∨ NewlyUsableAlias496 (old := old) right site row.left)

theorem gained_constructor_has_an_actual_new_route_reason496 {s : State} {old now : Table}
    (left : Attached s old) (right : Attached s now) {site : Nat} {tag : Tag}
    (notBefore : ¬ Knows (restriction (support left)) site tag)
    (nowKnown : Knows (restriction (support right)) site tag) :
    ProjectedConstructorChange496 (old := old) right site tag := by
  obtain ⟨row,current,route,tagged⟩ := nowKnown
  refine ⟨row,(visible_iff right _).mp current,tagged,route,?_⟩
  by_cases previous : row ∈ visible old
  · rcases a_projected_alias_is_old_or_has_a_new_actual_step496 left right route with before|step
    · exact False.elim (notBefore ⟨row,(visible_iff left _).mpr previous,before,tagged⟩)
    · exact .inr step
  · exact .inl previous

theorem a_false_to_true_lower_read_has_a_new_constructor_or_alias496
    {s : State} {old now : Table} (left : Attached s old) (right : Attached s now) (site : Nat)
    (before : checkProjectedConstructor496 s old site = false)
    (after : checkProjectedConstructor496 s now site = true) :
    ∃ tag, ProjectedConstructorChange496 (old := old) right site tag := by
  obtain ⟨tag,known⟩ := (check_projected_constructor_exact496 right site).mp after
  refine ⟨tag,gained_constructor_has_an_actual_new_route_reason496 left right ?_ known⟩
  intro existing
  have yes := (check_projected_constructor_exact496 left site).mpr ⟨tag,existing⟩
  rw [before] at yes
  cases yes

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
