import Yulang.I143ResolvedCoreResume678

/-! A finite-clause completeness bridge, not a complete resumption theorem.
It discharges the old flat rejection gate whenever the original clause has
a model. Recovery still requires the actual packed solver's grammar checks. -/
namespace Yulang.I143.C678.ClauseRecovery
open Yulang.I141.C675 (flatLower flatAtom appendFlat flatProblem solveClause)
open CommonEffectRequestGeneration (Computation RowExpr)
open CommonEffectClauses (Atom Clause All)
open CommonEffectPackedClauses (pack typeAtoms)
open Core.PresenceGeneration (Comp extend)

variable {scopes n : Nat}

private abbrev Flat := CommonRowHeadFlow.Problem n
private abbrev FlatModels := @CommonRowHeadFlow.Models n

private theorem append_models (first last : Flat) (rows : Fin n → Common.Row)
    (hf : FlatModels first rows) (hl : FlatModels last rows) :
    FlatModels (appendFlat first last) rows := by
  refine ⟨?_,?_⟩
  · intro atom member
    rcases List.mem_append.mp member with h | h
    · exact hf.1 atom h
    · exact hl.1 atom h
  · intro head member
    rcases List.mem_append.mp member with h | h
    · exact hf.2 head h
    · exact hl.2 head h

private theorem empty_models (rows : Fin n → Common.Row) :
    FlatModels ⟨[],[]⟩ rows := by
  constructor <;> intro x hx <;> cases hx

private def upperRow (assignment : Fin n → Computation) : Option (Fin n) → Common.Row
  | some target => (assignment target).2
  | none => Common.rowEmpty

/-- Keeping the variable and head fragments cannot invent a contradiction
when the original signed lower row already fits the upper row. -/
theorem flatLower_necessary (assignment : Fin n → Computation)
    (lower : RowExpr scopes (Fin n)) (upper : Option (Fin n))
    (holds : Common.rowLe (lower.eval assignment) (upperRow assignment upper)) :
    FlatModels (flatLower upper lower) (fun i => (assignment i).2) := by
  induction lower with
  | var source =>
    cases upper with
    | none =>
      refine ⟨?_,?_⟩
      · intro a ha
        have e : a = RowFlowSchemes.FlatConstraint.pure source := List.mem_singleton.mp ha
        subst a
        exact holds
      · intro a ha; cases ha
    | some target =>
      refine ⟨?_,?_⟩
      · intro a ha
        have e : a = RowFlowSchemes.FlatConstraint.flow source target := List.mem_singleton.mp ha
        subst a
        exact holds
      · intro a ha; cases ha
  | head key =>
    cases upper with
    | none => exact empty_models _
    | some target =>
      refine ⟨?_,?_⟩
      · intro a ha; cases ha
      · intro a ha
        have e : a = (target, CommonSignedExpressionGraph.rawHead scopes key) :=
          List.mem_singleton.mp ha
        subst a
        exact (CommonSignedExpressionGraph.head_le_iff key _).mp holds
  | union first last ihf ihl =>
    apply append_models
    · exact ihf (fun o m => holds o (.inl m))
    · exact ihl (fun o m => holds o (.inr m))
  | empty | protect | release | residual => exact empty_models _

theorem flatProblem_necessary (assignment : Fin n → Computation)
    (atoms : List (Atom scopes (Fin n))) (holds : All assignment atoms) :
    FlatModels (flatProblem atoms) (fun i => (assignment i).2) := by
  induction atoms with
  | nil => exact empty_models _
  | cons atom rest ih =>
    apply append_models
    · have ha := holds atom (by simp)
      cases atom with
      | tyLe _ _ => exact empty_models _
      | rowLe lower upper =>
        cases upper with
        | empty => exact flatLower_necessary assignment lower none ha
        | var target => exact flatLower_necessary assignment lower (some target) ha
        | join _ _ => exact empty_models _
    · exact ih (fun a found => holds a (List.mem_cons_of_mem _ found))

/-- A real normalized clause model is represented by the same old
executable solveClause, provided its existing generated grammar and width
conditions hold. Equivalence is semantic, not structural type equality. -/
theorem solveClause_recovers_normal (clause : Clause scopes (Option Empty))
    (result : Computation)
    (held : clause.Satisfiable (extend Empty.elim result))
    (good : PresenceGeneratedChildGrammar.GoodAtoms (typeAtoms (pack clause)))
    (widths : PresenceGeneratedWidth.WidthAtoms (typeAtoms (pack clause))) :
    ∃ a ∈ solveClause clause, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) result := by
  obtain ⟨assignment, output, models⟩ := (CommonEffectPackedClauses.pack_exact clause result).mp held
  have flat := flatProblem_necessary assignment (pack clause) models
  have checked := CommonRowHeadFlow.models_check flat
  obtain ⟨compiledValues, accepted, back⟩ :=
    (CommonEffectPackedClauses.compile_exact (pack clause) assignment).mp models
  obtain ⟨scheme, found, rowParameters, valueParameters, rowEq, valueEq⟩ :=
    (CommonEffectPackedClauses.solve_all_instances_exact (pack clause) good widths _ _).mp accepted
  let a : Yulang.I141.C675.Alternative scopes := ⟨clause,scheme⟩
  refine ⟨a, ?_, rowParameters, valueParameters, ?_⟩
  · unfold solveClause
    dsimp only
    rw [CommonRowHeadSolver.solve, ite_eq_left checked]
    exact List.mem_map.mpr ⟨scheme, found, rfl⟩
  · let c := CommonPresenceConstraintGraph.compile (typeAtoms (pack clause))
    let i := Fin.last clause.locals
    have same := congrFun back i
    have ⟨sameV,sameR⟩ := Prod.mk.inj same
    have typeEq := valueEq (c.input i)
    have rowEq' := congrFun rowEq i
    have outV := congrArg Prod.fst output
    have outR := congrArg Prod.snd output
    unfold Common.CompEquivalent
    change Common.Equivalent ((scheme.instantiateValues rowParameters valueParameters) (c.input i)) result.1 ∧
      Common.rowLe ((scheme.instantiateRows rowParameters) i) result.2 ∧
      Common.rowLe result.2 ((scheme.instantiateRows rowParameters) i)
    change compiledValues (c.input i) = (assignment i).1 at sameV
    rw [sameV, outV] at typeEq
    rw [rowEq',outR]
    exact ⟨typeEq,Common.rowLe_refl _,Common.rowLe_refl _⟩

end Yulang.I143.C678.ClauseRecovery
