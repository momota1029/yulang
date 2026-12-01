import Yulang.GeneralDeclarativeI65I74G21FiniteUnionSeparationRoster542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def unionForkWrittenPremise542 : List UnionRowConstraint541 :=
  [(.var 0, .join (.var 1) (.var 2))]

def unionForkWrittenQueries542 : List UnionRowConstraint541 :=
  [(.var 0,.var 1),(.var 0,.var 2)]

/-- The same fitting assignment refutes both directions on the two arms,
not just two independently chosen fitting assignments. -/
theorem one_fit_of_the_written_union_fork_refutes_both_arms542 :
    ∃ m : AuthoredAssignment541, ModelsActualUnionSlice541 unionForkWrittenPremise542 m ∧
      ¬ Common.rowLe (m 0).2 (m 1).2 ∧ ¬ Common.rowLe (m 0).2 (m 2).2 := by
  let m := oneActualUnionSeparatingAssignment542 unionForkWrittenPremise542 unionForkWrittenQueries542
  refine ⟨m,the_one_common_union_separator_satisfies_all_actual_written_premises542 _ _,?_,?_⟩
  · exact one_concrete_union_model_simultaneously_refutes_every_listed_false_query542
      unionForkWrittenPremise542 unionForkWrittenQueries542 (a := .var 0) (b := .var 1)
      (by simp [unionForkWrittenQueries542])
      includes_union_without_including_either_branch541.1
  · exact one_concrete_union_model_simultaneously_refutes_every_listed_false_query542
      unionForkWrittenPremise542 unionForkWrittenQueries542 (a := .var 0) (b := .var 2)
      (by simp [unionForkWrittenQueries542])
      includes_union_without_including_either_branch541.2

/-- A model on only one possible occurrence cannot witness both failures.
Thus separating this finite query roster is genuinely more than a single probe. -/
theorem one_occurrence_cannot_simultaneously_refute_both_union_fork_arms542
    (m : AuthoredAssignment541) (k₀ : Common.Occurrence)
    (fit : ModelsActualUnionSlice541 unionForkWrittenPremise542 m)
    (single : ∀ k, (m 0).2 k → k = k₀) :
    Common.rowLe (m 0).2 (m 1).2 ∨ Common.rowLe (m 0).2 (m 2).2 := by
  classical
  have fork : ∀ k, (m 0).2 k → (m 1).2 k ∨ (m 2).2 k :=
    fit (.var 0,.join (.var 1) (.var 2)) (List.Mem.head _)
  by_cases b : (m 1).2 k₀
  · exact Or.inl (fun k fromA => (single k fromA).symm ▸ b)
  · apply Or.inr
    intro k fromA
    exact (fork k fromA).resolve_left (fun yes => b ((single k fromA) ▸ yes))

end Yulang.G21OriginalKind535
