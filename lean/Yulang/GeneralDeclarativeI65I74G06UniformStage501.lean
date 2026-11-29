import Yulang.GeneralDeclarativeI65I74G06FiniteStage501
import Yulang.GeneralDeclarativeI65I74G06SourceViewInvariance500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Table)

theorem g06_fixed_ordinary_problem_has_one_finite_stage_with_all_union_supported_rows501
    {s : GeneralDeclarativeHead320.State} (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (stage : ∀ n, Supported s (done n)) (union : Supported s (fun owner => ∃ n, done n owner))
    (same : ∀ n row origin, (stage n).derivesFrom row origin ↔ union.derivesFrom row origin) :
    ∃ i, ∀ j, i ≤ j → ∀ row : Equation,
      row ∈ (restriction (stage j)).equations ↔ row ∈ (restriction union).equations := by
  let present := fun j row => row ∈ (restriction (stage j)).equations
  have inc (i j : Nat) (above : i ≤ j) (row : Equation) (earlier : present i row) :
      present j row := by
    exact g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
      (stage i) (stage j) (fun r o => (same i r o).trans (same j r o).symm) (grows i j above) earlier
  have appears : ∀ row ∈ (restriction union).equations, ∃ i, present i row := by
    intro row inUnion
    obtain ⟨origin,derived,available⟩ := (backed_iff union row).mp inUnion
    cases available with
    | source =>
      exact ⟨0,(backed_iff (stage 0) row).mpr ⟨.source,(same 0 row _).mpr derived,.source⟩⟩
    | @completed owner settled =>
      obtain ⟨i,ready⟩ := settled
      exact ⟨i,(backed_iff (stage i) row).mpr ⟨.output owner,(same i row _).mpr derived,.completed ready⟩⟩
  obtain ⟨i,all⟩ := g06_finite_list_of_ever_present_items_has_a_common_stage501
    (restriction union).equations present inc appears
  refine ⟨i,fun j above row => ⟨?_,all j above row⟩⟩
  intro there
  exact g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
    (stage j) union (same j) (fun _ doneThere => ⟨j,doneThere⟩) there

theorem g06_fixed_problem_envelope_has_one_stage_equal_to_union_for_every_packet501
    {p : FullProblem} (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (stage : ∀ n, Supported p.old.state.core.current.ordinary (done n))
    (union : Supported p.old.state.core.current.ordinary (fun owner => ∃ n, done n owner))
    (same : ∀ n row origin, (stage n).derivesFrom row origin ↔ union.derivesFrom row origin)
    (t : Nat → Table) (limitTable : Table)
    (exactAt : ∀ n, G06SupportExact498 (stage n) (t n)) (exactLimit : G06SupportExact498 union limitTable)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498) :
    ∃ i, ∀ j, i ≤ j →
      checkG06ConcreteEnvelope499 p (t j) frame conflict =
        checkG06ConcreteEnvelope499 p limitTable frame conflict := by
  obtain ⟨i,all⟩ := g06_fixed_ordinary_problem_has_one_finite_stage_with_all_union_supported_rows501
    done grows stage union same
  refine ⟨i,fun j above => ?_⟩
  funext r w
  exact g06_same_literal_packet_is_invariant_under_exact_support_table_presentation500
    (exactAt j) exactLimit (all j above) frame conflict r w

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
