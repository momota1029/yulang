import Yulang.GeneralDeclarativeI65I74G06UniformStage501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Backed Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Table)

theorem g06_backed_row_inclusion_makes_the_restriction_a_sublist501
    {s : GeneralDeclarativeHead320.State} {before after : Nat → Prop}
    (first : Supported s before) (last : Supported s after)
    (rows : (restriction first).equations ⊆ (restriction last).equations) :
    (restriction first).equations.Sublist (restriction last).equations := by
  classical
  have identity : (restriction first).equations =
      (restriction last).equations.filter (fun row => decide (Backed first row)) := by
    change s.equations.filter (fun row => decide (Backed first row)) =
      (s.equations.filter (fun row => decide (Backed last row))).filter
        (fun row => decide (Backed first row))
    rw [List.filter_filter]
    apply List.filter_congr
    intro row _present
    have transfer (b : Backed first row) : Backed last row :=
      (backed_iff last row).mp (rows ((backed_iff first row).mpr b))
    by_cases yes : Backed first row
    · simp [yes,transfer yes]
    · simp [yes]
  rw [identity]
  exact List.filter_sublist

theorem g06_a_changed_packet_forces_strict_growth_of_the_supported_list501
    {p : FullProblem} {prior next : Table} {earlier later : Nat → Prop}
    {s₁ : Supported p.old.state.core.current.ordinary earlier}
    {s₂ : Supported p.old.state.core.current.ordinary later}
    (previous : G06SupportExact498 s₁ prior) (current : G06SupportExact498 s₂ next)
    (rows : (restriction s₁).equations ⊆ (restriction s₂).equations)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (r : Sum Flat481.FlatReport G06Report498) (w : Sum Flat481.FlatWitness G06FiniteWitness498)
    (changed : checkG06ConcreteEnvelope499 p prior frame conflict r w ≠
      checkG06ConcreteEnvelope499 p next frame conflict r w) :
    (restriction s₁).equations.length < (restriction s₂).equations.length := by
  have sub := g06_backed_row_inclusion_makes_the_restriction_a_sublist501 s₁ s₂ rows
  apply Nat.lt_of_le_of_ne sub.length_le
  intro size
  have exactRows : ∀ row, row ∈ (restriction s₁).equations ↔ row ∈ (restriction s₂).equations := by
    intro row
    rw [sub.eq_of_length size]
  exact changed (g06_same_literal_packet_is_invariant_under_exact_support_table_presentation500
    previous current exactRows frame conflict r w)

theorem g06_number_of_observed_checker_changes_is_bounded_by_ordinary_rows501
    {p : FullProblem} (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (stage : ∀ n, Supported p.old.state.core.current.ordinary (done n))
    (same : ∀ n row origin, (stage n).derivesFrom row origin ↔ (stage (n+1)).derivesFrom row origin)
    (t : Nat → Table) (exactAt : ∀ n, G06SupportExact498 (stage n) (t n))
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (observed : Nat → Bool)
    (changed : ∀ n, observed n = true → ∃ r w,
      checkG06ConcreteEnvelope499 p (t n) frame conflict r w ≠
        checkG06ConcreteEnvelope499 p (t (n+1)) frame conflict r w) (n : Nat) :
    ((List.range n).countP observed + (restriction (stage 0)).equations.length ≤
        (restriction (stage n)).equations.length) ∧
    ((restriction (stage n)).equations.length ≤ p.old.state.core.current.ordinary.equations.length) := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      have rows := g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
        (stage n) (stage (n+1)) (same n) (grows n (n+1) (Nat.le_succ n))
      have mono := (g06_backed_row_inclusion_makes_the_restriction_a_sublist501 (stage n) (stage (n+1)) rows).length_le
      cases actual : observed n with
      | false => simpa [List.range_succ,List.countP_append,actual] using Nat.le_trans ih mono
      | true =>
        obtain ⟨r,w,diff⟩ := changed n actual
        have strict := g06_a_changed_packet_forces_strict_growth_of_the_supported_list501
          (exactAt n) (exactAt (n+1)) rows frame conflict r w diff
        rw [List.range_succ,List.countP_append]
        simp only [List.countP_singleton,actual,ite_true]
        exact Nat.le_trans (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.succ_le_succ ih) strict
  · classical
    exact List.length_filter_le _ _

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
