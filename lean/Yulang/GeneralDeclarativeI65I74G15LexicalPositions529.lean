import Yulang.GeneralDeclarativeI65I74G15WhereAt529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 OriginalWhereRequest400)
open GeneralDeclarations (Clause)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeEmissionOperands322 (Compound)
open GeneralDeclarativeSourceEmission322 (useArg exact_at source_var)
open GeneralDeclarativeWhere319 (Capture)

theorem actual_lexical_binder_is_inherited_at_its_own_original_clause_and_argument529
    {s : GeneralDeclarativeI65.State} {q : Request} (f : AuthoredBodyFrame393 s q)
    {ci ai : Nat} {c : Clause} {pat : Pattern} {n : Nat}
    (clause : f.decl.requirements[ci]? = some c) (arg : c.arguments[ai]? = some pat)
    (bare : normalize pat = .var n) :
    ∃ original,
      (frameWhereKids400 f)[ci]? = some original ∧
        original.occurrence = q.occurrence ++ [ci] ∧
        original.demand.arguments[ai]? = some (f.names.input n) := by
  refine ⟨OriginalWhereRequest400 q ci (f.whereFor c),
    every_written_clause_keeps_its_same_instantiated_lexical_request529 f ci c clause,rfl,?_⟩
  have h := exact_at f.names (f.placement.compound c) 0 c.arguments ai arg
  rw [source_var _ _ _ bare] at h
  exact h

theorem a_real_nonvariable_lexical_argument_retains_only_that_original_placement529
    {s : GeneralDeclarativeI65.State} {q : Request} (f : AuthoredBodyFrame393 s q)
    {ci ai : Nat} {c : Clause} {pat : Pattern}
    (clause : f.decl.requirements[ci]? = some c) (arg : c.arguments[ai]? = some pat)
    (structural : Compound pat) :
    ∃ original,
      (frameWhereKids400 f)[ci]? = some original ∧
        original.occurrence = q.occurrence ++ [ci] ∧
        original.demand.arguments[ai]? = some (f.placement.compound c ai) := by
  have chosen : useArg f.names (f.placement.compound c ai) pat = f.placement.compound c ai := by
    cases k : normalize pat with
    | var n => exact False.elim (structural n k)
    | app n xs => simp only [useArg,k]
    | record n l r => simp only [useArg,k]
    | variant n p => simp only [useArg,k]
    | join l r => simp only [useArg,k]
  refine ⟨OriginalWhereRequest400 q ci (f.whereFor c),
    every_written_clause_keeps_its_same_instantiated_lexical_request529 f ci c clause,rfl,?_⟩
  have value := exact_at f.names (f.placement.compound c) 0 c.arguments ai arg
  rw [Nat.zero_add,chosen] at value
  exact value

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
