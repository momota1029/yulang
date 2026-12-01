import Yulang.GeneralDeclarativeI65I74G07HybridBoundReach512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation Models)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Subtype subtype_refl)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeLowerKnown321 (alias_refl)

def appendWrittenSelfAlias512 (s : Raw511) (n : Nat) : Raw511 :=
  {s with equations := s.equations ++ [⟨n,.variable n⟩]}

theorem appended_written_self_alias_changes_neither_ordinary_models_nor_constraints512
    (s : Raw511) (n : Nat) (m : Assignment) :
    Models (appendWrittenSelfAlias512 s n) m ↔ Models s m := by
  constructor
  · intro fit
    exact ⟨fit.1,fun e used => fit.2 e (List.mem_append_left _ used)⟩
  · intro fit
    refine ⟨fit.1,?_⟩
    intro e used
    change e ∈ s.equations ++ [⟨n,.variable n⟩] at used
    rcases List.mem_append.mp used with old|added
    · exact fit.2 _ old
    · have same := List.mem_singleton.mp added
      subst e
      exact ⟨subtype_refl _,subtype_refl _⟩

theorem folded_mixed_bound_proofs_ignore_appended_written_self_aliases512
    (s : Raw511) (n a b : Nat) :
    HybridBoundReach512 (appendWrittenSelfAlias512 s n) a b ↔ HybridBoundReach512 s a b := by
  constructor
  · intro h
    induction h with
    | ordinary proof => exact .ordinary proof
    | forward used =>
      rcases List.mem_append.mp used with old|added
      · exact .forward old
      · have same := List.mem_singleton.mp added
        cases same
        exact .ordinary (.refl _)
    | backward used =>
      rcases List.mem_append.mp used with old|added
      · exact .backward old
      · have same := List.mem_singleton.mp added
        cases same
        exact .ordinary (.refl _)
    | trans _ _ first last => exact .trans first last
  · intro h
    induction h with
    | ordinary proof => exact .ordinary proof
    | forward used => exact .forward (List.mem_append_left _ used)
    | backward used => exact .backward (List.mem_append_left _ used)
    | trans _ _ first last => exact .trans first last

theorem original_raw_aliases_ignore_appended_written_self_aliases512
    (s : Raw511) (n a b : Nat) :
    GeneralDeclarativeLowerKnown321.Alias (appendWrittenSelfAlias512 s n) a b ↔
      GeneralDeclarativeLowerKnown321.Alias s a b := by
  constructor
  · intro h
    induction h with
    | bounds first last => exact .bounds first last
    | forward used =>
      rcases List.mem_append.mp used with old|added
      · exact .forward old
      · have same := List.mem_singleton.mp added
        cases same
        exact alias_refl _
    | backward used =>
      rcases List.mem_append.mp used with old|added
      · exact .backward old
      · have same := List.mem_singleton.mp added
        cases same
        exact alias_refl _
    | trans _ _ first last => exact .trans first last
  · intro h
    induction h with
    | bounds first last => exact .bounds first last
    | forward used => exact .forward (List.mem_append_left _ used)
    | backward used => exact .backward (List.mem_append_left _ used)
    | trans _ _ first last => exact .trans first last

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
