import Yulang.GeneralDeclarativeI65I74G19Goal533
import Yulang.GeneralDeclarativeWitnessCompiler350

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralDeclarativeI65.I72
open GeneralDeclarations (Clause)
open GeneralDeclarativeHead320 (Equation environment)
open GeneralDeclarativeWitnessCompiler350 (Context preparation portNames whereBatch placed)
open GeneralDeclarativeClauseBatch327 (Port)
open GeneralDeclarativeSourceEmission322 (useOutput)
open GeneralDeclarativeEmissionOutputs322 (Direct)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralDeclarationPatterns (normalize)
open GeneralNominalCenteredHeadMatExpressions (Expr translate value)
open CommonNominalFullCarrier (Equivalent subtype_trans)

/-- The old compiler's source batch is replayed independently of the
offered diagnostic. Its names/placement and original declaration are
those used to generate the class's actual written where clauses. -/
structure CompilerOperands533 {s q} (c : OriginalClass533 s q) where
  ctx : Context
  decl : ctx.decl = c.frame.decl
  request : ctx.demand = q.demand
  registry : ctx.registry = GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.base.core.current
  interpretation : ctx.interp = GeneralSourceMetadataRows291.interpretation
    s.base.core.current.environment.source.snapshot
  before : GeneralDeclarativeHead320.State
  ports : List Port
  prepared : preparation ctx = some (before,ports)
  placement : placed ctx ports = c.frame.placement
  names : portNames ctx ports = c.frame.names
  rows : List Equation
  compiled : whereBatch ctx ports = some rows
  retained : rows ⊆ s.base.core.current.ordinary.equations

theorem original_named_output_is_at_its_written_clause_and_output_ordinal533
    {s q} (c : OriginalClass533 s q) (i : WhereAt533 c.frame)
    (clause : Clause) (atClause : c.frame.decl.requirements[i.val]? = some clause)
    (j : Nat) (eqn : GeneralDeclarations.Equation) (atOutput : clause.outputs[j]? = some eqn) :
    (originalKid533 c.frame i).demand.outputs[j]? =
      some (useOutput c.frame.decl c.frame.names (c.frame.placement.targets clause) eqn) := by
  rw [written_original_clause_supplies_its_physical_member533 c i clause atClause]
  change (clause.outputs.map (useOutput c.frame.decl c.frame.names
    (c.frame.placement.targets clause)))[j]? = _
  simp [atOutput]

/-- A non-binder output annotation is replayed at the two actual
ordinals, not located by looking for some row at an equal target. -/
structure CompilerOperand533 {s q} (c : OriginalClass533 s q) (x : CompilerOperands533 c)
    (i : WhereAt533 c.frame) (j : Fin (originalKid533 c.frame i).demand.outputs.length) where
  clause : Clause
  atClause : c.frame.decl.requirements[i.val]? = some clause
  annotation : GeneralDeclarations.Equation
  atOutput : clause.outputs[j.val]? = some annotation
  directFalse : ¬ Direct c.frame.decl annotation
  sourceExpr : Expr
  decoded : translate x.ctx.registry.constructors x.ctx.interp (normalize annotation.rhs) = some sourceExpr

def CompilerOperand533.rhs {s q} {c : OriginalClass533 s q} {x : CompilerOperands533 c}
    {i : WhereAt533 c.frame} {j : Fin (originalKid533 c.frame i).demand.outputs.length}
    (p : CompilerOperand533 c x i j) : Expr :=
  logical c.frame.names.input .actual p.sourceExpr

theorem exact_compiler_operand_is_in_the_original_raw_constraints533
    {s q} {c : OriginalClass533 s q} {x : CompilerOperands533 c}
    {i : WhereAt533 c.frame} {j : Fin (originalKid533 c.frame i).demand.outputs.length}
    (p : CompilerOperand533 c x i j) :
    (⟨(rowAtOriginal533 c.frame i j).target,p.rhs⟩ : Equation) ∈ s.base.core.current.ordinary.equations := by
  have clause := List.mem_of_getElem? p.atClause
  have ann := List.mem_of_getElem? p.atOutput
  have output := original_named_output_is_at_its_written_clause_and_output_ordinal533
    c i p.clause p.atClause j.val p.annotation p.atOutput
  rw [List.getElem?_eq_getElem j.isLt] at output
  have actual := Option.some.inj output
  apply x.retained
  apply (GeneralDeclarativeWhereOutputBatch327.exact x.compiled _).mpr
  refine ⟨p.clause,?_,p.annotation,ann,?_,p.sourceExpr,p.decoded,?_⟩
  · rw [x.decl]; exact clause
  · rw [x.decl]; exact p.directFalse
  · unfold rowAtOriginal533 CompilerOperand533.rhs
    dsimp only
    have sameTarget := congrArg (fun (placement : GeneralDeclarativeEmissionForest322.Placement) =>
      placement.targets p.clause) x.placement
    change x.ctx.targets p.clause = c.frame.placement.targets p.clause at sameTarget
    exact (congrArg (fun out : GeneralSourceState.Output => Equation.mk out.target
      (logical c.frame.names.input .actual p.sourceExpr)) actual).trans (by
      rw [x.decl,x.names,sameTarget])

theorem two_original_compiler_outputs_with_the_same_name_exclude_any_fitting_extension533
    {s q} {c : OriginalClass533 s q} {x : CompilerOperands533 c}
    {i i' : WhereAt533 c.frame}
    {j : Fin (originalKid533 c.frame i).demand.outputs.length}
    {j' : Fin (originalKid533 c.frame i').demand.outputs.length}
    (p : CompilerOperand533 c x i j) (r : CompilerOperand533 c x i' j')
    (first : i ∈ c.positions) (second : i' ∈ c.positions)
    (name : (rowAtOriginal533 c.frame i j).name = (rowAtOriginal533 c.frame i' j').name)
    (disagree : ∀ (m : Model), FitsFull s m →
      ¬ Equivalent (value (environment m.assignment) .actual p.rhs) (value (environment m.assignment) .actual r.rhs)) :
    ClassConflict533 c := by
  rintro ⟨m,fit,joined⟩
  have pRow := exact_compiler_operand_is_in_the_original_raw_constraints533 p
  have rRow := exact_compiler_operand_is_in_the_original_raw_constraints533 r
  have a := fit.1.1.1.2 _ pRow
  have b := fit.1.1.1.2 _ rRow
  have e := joined _ ((whole_class_rows_are_exactly_the_original_output_positions533 ..).mpr ⟨i,first,j,rfl⟩)
    _ ((whole_class_rows_are_exactly_the_original_output_positions533 ..).mpr ⟨i',second,j',rfl⟩) name
  exact disagree m fit ⟨subtype_trans a.2 (subtype_trans e.1 b.1),
    subtype_trans b.2 (subtype_trans e.2 a.1)⟩

end Yulang.MergedChild533
