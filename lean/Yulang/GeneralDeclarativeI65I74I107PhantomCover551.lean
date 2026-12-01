import Yulang.GeneralDeclarativeI65I74I107FiniteCycle551
import Yulang.GeneralDeclarativeI65I74I107UnusedPath550

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument)

theorem no_actual_strict_edge_leaves_the_equality_support_of_an_all_unused_nominal551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    {key : Nat} {ps : List Parameter} (registered : table[key]? = some ps)
    (unused : ∀ p ∈ ps, p.variance = .unused) (xs : List (Argument Nat))
    {x y} (inSupport : EqualityRun551 table m x (.nominal key xs))
    (strict : ActiveNativeChild table x y ∨ extra x y) : False := by
  have fromRoot : DeclaredQuotientPath table m extra true (.nominal key xs) y :=
    prepend_declared_equality_run_to_original_path551
      (equality_runs_reverse551 inSupport) (.structural strict (.nil _))
  have bad := a_nominal_with_only_unused_parameters_can_take_no_strict_quotient_path
    oldEdges registered unused fromRoot ⟨xs,rfl⟩
  cases bad

def allUnusedNominalCover551
    (table : Registry) (m : Assignment550) (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (key : Nat) (ps : List Parameter) (registered : table[key]? = some ps)
    (unused : ∀ p ∈ ps, p.variance = .unused) (xs : List (Argument Nat)) :
    FixedModelQuotientCover551 table m extra 1 where
  support x := EqualityRun551 table m x (.nominal key xs)
  key _ := 0
  repr _ := .nominal key xs
  edge _ _ := false
  same_stays p step := .cons ⟨step.2,step.1⟩ p
  strict_stays p step := False.elim
    (no_actual_strict_edge_leaves_the_equality_support_of_an_all_unused_nominal551 oldEdges registered unused xs p step)
  same_key _ _ := rfl
  to_repr p := p
  strict_to_edge p step := False.elim
    (no_actual_strict_edge_leaves_the_equality_support_of_an_all_unused_nominal551 oldEdges registered unused xs p step)
  edge_to_strict nope := by cases nope

theorem computed_singleton_phantom_cover_does_not_report_a_strict_return551
    (table : Registry) (m : Assignment550) (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (key name : Nat) (registered : table[key]? = some [⟨.value,.unused⟩]) :
    let c := allUnusedNominalCover551 table m extra oldEdges key [⟨.value,.unused⟩] registered
      (fun p mem => by have e := List.mem_singleton.mp mem; cases e; rfl)
      [.inl (.point (.ordinary (.var name)))]
    finiteCoverReturn551 c.edge 0 = false ∧
      ¬ DeclaredStrictReturn table m extra (.nominal key [.inl (.point (.ordinary (.var name)))]) := by
  dsimp only
  exact ⟨rfl,the_phantom_argument_cannot_be_a_strict_return_in_the_declared_quotient table m key name registered extra oldEdges⟩

theorem a_two_vertex_strict_cycle_is_detected_but_a_single_outgoing_edge_is_not551 :
    finiteCoverReturn551 (n := 2) (fun a b => decide (a ≠ b)) 0 = true ∧
    finiteCoverReturn551 (n := 2) (fun a b => decide (a.val = 0 ∧ b.val = 1)) 0 = false ∧
    finiteCoverReturn551 (n := 1) (fun _ _ => true) 0 = true ∧
    finiteCoverReturn551 (n := 1) (fun _ _ => false) 0 = false := by
  decide +kernel

end Yulang.I107FixedGoals550
