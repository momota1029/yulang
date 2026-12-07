import Yulang.I143ScopedResumeTrial678
import Yulang.I143ClauseRecovery678
import Yulang.I143MixedPairShape678

/-! A conditional completeness bridge for actual clauses whose original
worklist has no rigid comparison to inspect. It does not assume the
generated child grammar, and applies to synthesized nested lattice extrema. -/
namespace Yulang.I143.C678.NoRigid

open Common (Row Ty Equivalent)
open CommonEffectRequestGeneration (Computation)
open CommonSignedValueUnionSolver (Scheme Models solve fromPairs fromPairs_models models_append)
open CommonSignedUnionCompilation (Problem)
open CommonPresenceConstraintGraph (splitAtoms compile)
open CommonBoundRefClosedSoundness (Extended encodedEdges)
open CommonBoundRefSolvedRows (auxiliaryRows)
open CommonOptionalPoolQueries (queries)
open PresenceNormalForm (Atom)
open PresenceOpenTailGenerationLowering (Pool)

variable {scopes inputs : Nat}

theorem run_no_rigid_exact (pool : Pool inputs) (edges : List (CommonBoundRefWorklist.Edge pool))
    (no : CommonBoundRefWorklist.rigid pool edges = [])
    (rows : Fin inputs → Row) (values : Fin pool.size → Ty) :
    CommonBoundRefWorklist.EdgesHold pool values edges ↔
      ∃ state ∈ CommonBoundRefWorklist.run pool edges,
        state.Models (CommonBoundRefWorklist.edgeHolds pool values)
          (CommonBoundRefWorklist.auxHolds pool rows values) := by
  have impossible (current : List (CommonBoundRefWorklist.Edge pool)) (same : current = edges)
      (e : CommonBoundRefWorklist.Edge pool) (found : e ∈ CommonBoundRefWorklist.rigid pool current) :
      False := by simp [same,no] at found
  have exactness := FiniteBranchingWorklist.run_models_exact_invariant
    (CommonBoundRefWorklist.inventory pool) (CommonBoundRefWorklist.rigid pool)
    (CommonBoundRefWorklist.inspect pool) (fun current => current = edges)
    (fun cur eq e he _ _ => (impossible cur eq e he).elim)
    (CommonBoundRefWorklist.edgeHolds pool values) (CommonBoundRefWorklist.auxHolds pool rows values)
    (fun cur eq _ e he => (impossible cur eq e he).elim)
    (fun cur eq e _ he => (impossible cur eq e he).elim) edges [] rfl
  exact (and_iff_left (by simp)).symm.trans exactness

def initialEdges (atoms : List (Atom (Fin inputs))) :=
  CommonBoundRefWorklist.originalEdges (splitAtoms atoms).pool (compile atoms).edges

def pendingRigid (atoms : List (Atom (Fin inputs))) :=
  CommonBoundRefWorklist.rigid (splitAtoms atoms).pool (initialEdges atoms)

theorem model_is_instance (atoms : List (Atom (Fin inputs))) (effects : Problem scopes inputs)
    (no : pendingRigid atoms = [])
    (rows : Fin inputs → Row) (values : Fin (splitAtoms atoms).pool.size → Ty)
    (model : Models atoms effects rows values) :
    ∃ scheme ∈ solve atoms effects, ∃ rowParameters : scheme.RowParameters,
      ∃ parameters : scheme.ValueParameters,
        scheme.instantiateRows rowParameters = rows ∧
        ∀ index, Equivalent (scheme.instantiateValues rowParameters parameters index) (values index) := by
  let pool := (splitAtoms atoms).pool
  have initial : CommonBoundRefWorklist.EdgesHold pool values (initialEdges atoms) :=
    (CommonBoundRefWorklist.original_edges_exact _ _ values).mpr model.1.2.1
  obtain ⟨state, stateReturned, stateModel⟩ :=
    (run_no_rigid_exact pool (initialEdges atoms) no rows values).mp initial
  have auxiliaryRowsModel := (CommonBoundRefSolvedRows.auxiliaryRows_exact state.aux
    (CommonBoundRefWorklist.run_row_or_true _ _ state stateReturned) rows values).mpr stateModel.2
  have joined : CommonSignedUnionCompilation.Models
      (effects ++ fromPairs ((splitAtoms atoms).rows ++ auxiliaryRows state.aux)) rows :=
    (models_append _ _ rows).mpr ⟨model.2, (fromPairs_models _ rows).mpr
      ((CommonBoundRefSolvedRows.rowsHold_append _ _ _).mpr ⟨model.1.2.2, auxiliaryRowsModel⟩)⟩
  obtain ⟨rowScheme, rowReturned, rowParameters, rowSame⟩ :=
    (CommonSignedUnionCompilation.solve_all_instances_exact _ rows).mp joined
  let expanded := CommonOptionalPool.extendValues pool (queries pool) rows values
  have expandedRealizes : CommonPresenceConstraintGraph.Realizes (Extended pool) rows expanded :=
    CommonOptionalPool.extend_realizes _ _ rows values model.1.1
  have expandedEdges : CommonPresenceConstraintGraph.EdgesHold (encodedEdges pool state) expanded := by
    intro edge member
    obtain ⟨original, included, rfl⟩ := List.mem_map.mp member
    exact (CommonBoundRefWorklist.extended_edge_exact pool rows values model.1.1 original).mpr
      (stateModel.1 original included)
  let scheme : Scheme pool := ⟨encodedEdges pool state, rowScheme⟩
  have returned : scheme ∈ solve atoms effects := List.mem_flatMap.mpr
    ⟨state, stateReturned, List.mem_map.mpr ⟨rowScheme, rowReturned, rfl⟩⟩
  refine ⟨scheme, returned, rowParameters, (CommonPresenceConstraintGraph.restrict _ expanded, expanded), rowSame, ?_⟩
  intro index
  change Equivalent
    (CommonPresenceClampedBounds.solve (Extended pool) (encodedEdges pool state)
      (rowScheme.instantiate rowParameters) (CommonPresenceConstraintGraph.restrict _ expanded) expanded
      (CommonOptionalPool.embed pool (queries pool) index)) (values index)
  rw [rowSame]
  have recovered := CommonPresenceClampedBounds.solve_retract _ _ rows expanded expandedRealizes expandedEdges
    (CommonOptionalPool.embed pool (queries pool) index)
  simpa only [expanded, CommonOptionalPool.extendValues_original] using recovered

open CommonEffectPackedClauses (pack typeAtoms rowConstraints)
open Yulang.I141.C675 (solveClause)

def clauseCheck (clause : CommonEffectClauses.Clause scopes (Option Empty)) : Bool :=
  (pendingRigid (typeAtoms (pack clause))).isEmpty

theorem solveClause_recovers (clause : CommonEffectClauses.Clause scopes (Option Empty))
    (result : Computation)
    (held : clause.Satisfiable (Core.PresenceGeneration.extend Empty.elim result))
    (checked : clauseCheck clause = true) :
    ∃ a ∈ solveClause clause, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) result := by
  obtain ⟨assignment, output, models⟩ := (CommonEffectPackedClauses.pack_exact clause result).mp held
  have flat := ClauseRecovery.flatProblem_necessary assignment (pack clause) models
  have flatAccepts := CommonRowHeadFlow.models_check flat
  obtain ⟨compiledValues, accepted, back⟩ :=
    (CommonEffectPackedClauses.compile_exact (pack clause) assignment).mp models
  obtain ⟨scheme, found, rowParameters, valueParameters, rowEq, valueEq⟩ :=
    model_is_instance (typeAtoms (pack clause)) (rowConstraints (pack clause))
      (List.isEmpty_iff.mp checked) _ _ accepted
  let a : Yulang.I141.C675.Alternative scopes := ⟨clause,scheme⟩
  refine ⟨a, ?_, rowParameters, valueParameters, ?_⟩
  · unfold solveClause
    dsimp only
    rw [CommonRowHeadSolver.solve, ite_eq_left flatAccepts]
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

/-- Scope of this recovery: the actual input first deferred, the actual
trial normalized, and every resulting clause passes a decidable
empty-rigid-worklist check. No assumed candidate, grammar or chosen model. -/
theorem recovers_checked
    (input : Yulang.I142.C677.Input scopes)
    (raw : CommonEffectFormula.Formula scopes (Option Empty))
    (pending : Yulang.I142.C677.infer input = .deferred raw)
    (clauses : List (CommonEffectClauses.Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (ScopedTrial.prepare raw) = some clauses)
    (checked : clauses.all clauseCheck = true)
    (out : CommonEffectRequestGeneration.Computation)
    (typed : Yulang.I142.C677.Declarative input out) :
    ∃ a ∈ (ScopedTrial.resume input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have model := (ScopedTrial.prepare_exact raw out).mpr ((actualDeferred_exact input raw pending out).mpr typed)
  obtain ⟨clause, member, realizes⟩ :=
    (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mpr model
  have pass := List.all_eq_true.mp checked clause member
  obtain ⟨a, fromClause, rows, values, eq⟩ := solveClause_recovers clause out realizes pass
  rw [ScopedTrial.normal_members input raw pending clauses normal]
  exact ⟨a,List.mem_flatMap.mpr ⟨clause,member,fromClause⟩,rows,values,eq⟩

/-- Recover exactly the least declared result of the actual mixed example
given its checked actual normalized clause list. -/
theorem mixed_recovers_checked
    (raw : CommonEffectFormula.Formula 1 (Option Empty))
    (pending : Yulang.I142.C677.infer MixedShape.input = .deferred raw)
    (clauses : List (CommonEffectClauses.Clause 1 (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (ScopedTrial.prepare raw) = some clauses)
    (checked : clauses.all clauseCheck = true) :
    ∃ a ∈ (ScopedTrial.resume MixedShape.input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) MixedShape.least :=
  recovers_checked MixedShape.input raw pending clauses normal checked MixedShape.least MixedShape.least_declared

end Yulang.I143.C678.NoRigid
