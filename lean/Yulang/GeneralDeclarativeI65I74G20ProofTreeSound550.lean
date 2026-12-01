import Yulang.GeneralDeclarativeI65I74G20Goal550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Model Fits)
open CommonRecursiveNominalIntervals
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives ContextDerivesArguments rowPart)
open Yulang.G21OriginalKind535 (OriginalKindInput original_kind_input_reads_both_native_sides_in_every_model)

theorem each_nested_comparison_tree_proves_its_exact_model_obligation
    {s : State} {U : G20OrdinarySupply} (m : Model) (fit : Fits s m)
    {context obligation tree} (h : G20TreeMeaning s U context obligation tree) :
    Obligation.Holds (ContextDerives s.modes m.assignment context) (rowPart m.assignment) obligation := by
  refine G20TreeMeaning.rec
    (motive_1 := fun c ob _ _ =>
      Obligation.Holds (ContextDerives s.modes m.assignment c) (rowPart m.assignment) ob)
    (motive_2 := fun c _ _ _ ps xs ys _ _ => ContextDerivesArguments s.modes m.assignment c ps xs ys)
    (motive_3 := fun c obs _ _ => ResultHolds (Obligation.Holds
      (ContextDerives s.modes m.assignment c) (rowPart m.assignment)) (some obs)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro c a b wire pf
    exact U.valueMeaning s a b wire pf m fit c
  · intro c a b wire pf
    simpa only [Obligation.Holds,GeneralDeclarativeWitnessFullIntervals357.row_args_exact] using
      U.rowMeaning s a b wire pf m fit
  · intro c key ps xs ys tape reg slot ih
    exact .nominal reg ih
  · intro c key arity i
    exact .nil c
  · intro c key arity i p ps a b xs ys crosses proofs tail decl allocation children rest ih₁ ih₂
    refine .cons ?_ ih₂
    apply (GeneralDeclarativeWitnessFullIntervals357.context_derives_argument_exact _ _ _ _ _ _).mpr
    apply (decompose_argument_exact _ _ _ _ _).mp
    rw [allocation]
    exact ih₁
  · intro c
    exact (result_some _ _).mpr (fun _ mem => False.elim (List.not_mem_nil mem))
  · intro c ob rest tree trees head tail ihHead ihTail
    apply (result_some _ _).mpr
    intro item mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ihHead
    · exact (result_some _ _).mp ihTail item later

theorem the_fixed_nested_window_judgment_has_the_exact_original_meaning_in_every_fitting_model
    {s : State} {q : GeneralDeclarativeI65.Request} {candidate : Nat}
    {K : PositiveK2Boundary s} {U : G20OrdinarySupply} {c : G20WindowCell}
    (data : ActualNestedWindow20 s q candidate K U c) (m : Model) (fit : Fits s m) :
    ∃ a : OriginalKindInput s q (c.wire candidate),
      m.nativeSyntax a.input.lower = some a.left.endpoint ∧
      m.nativeSyntax a.input.upper = some a.right.endpoint ∧
      ContextDerives s.modes m.assignment false a.left.endpoint a.right.endpoint := by
  obtain ⟨a,key,children,argsL,argsR,written,szL,szR,l,r,safeL,safeR,t⟩ := data
  exact ⟨a,(original_kind_input_reads_both_native_sides_in_every_model a m fit).1,
    (original_kind_input_reads_both_native_sides_in_every_model a m fit).2,
    each_nested_comparison_tree_proves_its_exact_model_obligation m fit t⟩

end Yulang.I107FixedGoals550
