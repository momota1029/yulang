import Yulang.GeneralDeclarativeI65I74G12Goal526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedTree401 NamedSlot401 MixedRhs401)
open GeneralDeclarationPatterns (Pattern normalize variablesArgs)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDictionaryAssociatedProvenance (Supplies)
open GeneralDeclarativeWhere319 (Capture)

/-- A named typed tree contains exact original captures, even where an
invariant nominal argument consumes an interval or a row projection. -/
theorem every_lexical_variable_in_a_bound_typed_tree_has_its_original_slot526
    {s : GeneralDeclarativeI65.State} {c : Bool} {p : Pattern} {slots : Nat → Option Capture}
    (tree : NamedMixedTree401 s slots c p) :
    ∀ n ∈ p.variables, ∃ cap, slots n = some cap := by
  refine MixedRhs401.rec
    (motive_1 := fun _ p _ => ∀ n ∈ p.variables, ∃ cap, slots n = some cap)
    (motive_2 := fun _ _ p _ => ∀ n ∈ p.variables, ∃ cap, slots n = some cap)
    (motive_3 := fun _ _ ps _ => ∀ n ∈ variablesArgs ps, ∃ cap, slots n = some cap)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tree
  · intro c n slot j seen
    have same : j = n := List.mem_singleton.mp seen
    subst j
    exact ⟨slot.val,slot.property⟩
  · intro c p q label a b here there j seen
    rcases List.mem_append.mp seen with h|h
    · exact here j h
    · exact there j h
  · intro c p tag a ih j seen
    exact ih j seen
  · intro c p q a b ha hb j seen
    rcases List.mem_append.mp seen with h|h
    · exact ha j h
    · exact hb j h
  · intro ps c params n use kinds exacts a ih j seen
    exact ih j seen
  · intro c n base use auth j gone; cases gone
  · intro c n use auth j gone; cases gone
  · intro c n use auth j gone; cases gone
  · intro c p q n use auth a b ha hb j seen
    have h : j ∈ p.variables ++ q.variables := by simpa [Pattern.variables,variablesArgs] using seen
    rcases List.mem_append.mp h with h|h
    · exact ha j h
    · exact hb j h
  · intro param c n kind mode slot j seen
    have same : j = n := List.mem_singleton.mp seen
    subst j
    exact ⟨slot.val,slot.property⟩
  · intro param c n kind mode slot j seen
    have same : j = n := List.mem_singleton.mp seen
    subst j
    exact ⟨slot.val,slot.property⟩
  · intro param c n kind mode slot j seen
    have same : j = n := List.mem_singleton.mp seen
    subst j
    exact ⟨slot.val,slot.property⟩
  · intro param c n kind mode slot j seen
    have same : j = n := List.mem_singleton.mp seen
    subst j
    exact ⟨slot.val,slot.property⟩
  · intro pat c p kind compound body ih j seen
    exact ih j seen
  · intro c j gone; cases gone
  · intro c p a ps as x y hx hy j seen
    rcases List.mem_append.mp seen with h|h
    · exact hx j h
    · exact hy j h

theorem the_default_lexical_slot_reads_only_the_actual_original_center526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (role name : Nat) (rhs : Roles.Term) (n : Nat) (capture : Capture) :
    f.slots (.default role name rhs) n = some capture ↔
      ∃ c : Capture, q.demand.arguments[n]? = some c ∧ capture = ⟨c.center,c.center,c.center⟩ := by
  unfold AuthoredBodyFrame393.slots
  constructor
  · intro yes
    obtain ⟨c,here,eq⟩ := Option.map_eq_some_iff.mp yes
    exact ⟨c,here,eq.symm⟩
  · rintro ⟨c,here,rfl⟩
    simp [here]

theorem no_actual_same_name_explicit_formula_can_coexist_with_an_accepted_default526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q) :
    OriginalDefaultAddresses526 f := by
  intro i a role name rhs isDefault
  have origin := a.origin
  rw [isDefault] at origin
  have absent : ∀ eq ∈ f.decl.associated, eq.name ≠ q.demand.outputs[i].name := by
    cases origin with
    | default _ absent _ => exact absent
  refine ⟨absent,?_⟩
  intro n occurs
  obtain ⟨cap,read⟩ := every_lexical_variable_in_a_bound_typed_tree_has_its_original_slot526 a.rhs n occurs
  rw [isDefault] at read
  obtain ⟨c,here,rfl⟩ := (the_default_lexical_slot_reads_only_the_actual_original_center526 f role name rhs n cap).mp read
  exact ⟨c,here,isDefault.symm ▸ read⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
