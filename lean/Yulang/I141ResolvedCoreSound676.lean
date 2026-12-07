import Yulang.I141ResolvedCore675

/-! Soundness of the frozen resolved recursive inference entry, not of a replacement solver. -/
namespace Yulang.I141.C676

open C675
open Core.PresenceGeneration (CompTerm extend)
open CommonEffectRequestGeneration (Computation localEnv)
open CommonEffectFormula (Formula Scheme)
open CommonEffectRecursiveSource (Binding)
open CommonEffectRecursiveGeneration (ContextRel EnvRel)
open CommonEffectClauses (Clause)
open CommonEffectPackedClauses (pack)
open CommonEffectClauseNormalisation (normalise)

variable {scopes : Nat}

/-- Removing a universal over no local names does not change its models. -/
theorem erase_zero_universals_exact (formula : Formula scopes α)
    (assignment : α → Computation) :
    (eraseZeroUniversals formula).Holds assignment ↔ formula.Holds assignment := by
  induction formula with
  | core | rowLe => rfl
  | and first last ihf ihl => exact and_congr (ihf assignment) (ihl assignment)
  | or first last ihf ihl => exact or_congr (ihf assignment) (ihl assignment)
  | existsSlot body ih => exact exists_congr (fun _ => ih _)
  | existsTypes count body ih => exact exists_congr (fun _ => ih _)
  | forallTypes count body ih =>
    cases count with
    | zero =>
      change ((eraseZeroUniversals body).rename (Sum.elim id Fin.elim0)).Holds assignment ↔
        ∀ locals : Fin 0 → Common.Ty, body.Holds (localEnv assignment locals)
      rw [Formula.holds_rename, ih]
      have env (locals : Fin 0 → Common.Ty) :
          localEnv assignment locals = assignment ∘ Sum.elim id Fin.elim0 := by
        funext name
        cases name with
        | inl a => rfl
        | inr i => exact Fin.elim0 i
      constructor
      · intro held locals
        rwa [env]
      · intro held
        simpa only [env] using held Fin.elim0
    | succ count => exact forall_congr' (fun _ => ih _)

private theorem closed_context_related (signatures : List CommonEffectRecursiveSource.SemanticSignature)
    (context : List (CompTerm Empty)) (result : Computation) :
    EnvRel (scopes := scopes) signatures (extend Empty.elim result)
      (context.map (fun term => Scheme.mono (term.rename some)))
      (context.map (fun term => Binding.mono (term.eval Common.model Empty.elim))) := by
  induction context with
  | nil => exact EnvRel.nil _ _
  | cons term rest ih =>
    have same : (term.rename some).eval Common.model (extend Empty.elim result) =
        term.eval Common.model Empty.elim := by
      rw [CompTerm.eval_rename]
      rfl
    simpa only [List.map_cons, ← same] using ih.mono (term.rename some)

/-- The generated constraint refers to the very same declared environment and
output as the independent typing judgement. -/
theorem raw_models_exact (input : Input scopes) (result : Computation) :
    (raw input).Holds (extend Empty.elim result) ↔ Declarative input result := by
  have related : ContextRel (declaredSignatures input)
      (CommonEffectDeclarationInterpretation.renameAll some input.declarations)
      (extend Empty.elim result) (syntaxContext input) (declaredContext input) := by
    refine ⟨?_, closed_context_related _ _ _⟩
    rw [CommonEffectDeclarationInterpretation.interpretAll_rename]
    rfl
  exact CommonEffectRecursiveExact.generate_recursive_effect_exact
    _ input.body.embed _ _ _ (CompTerm.var none) related

/-- Every actual return of the signed solver satisfies its original packed clause.
The flat guard is only a gate; no soundness axiom for it is needed. -/
theorem solve_clause_members_model (clause : Clause scopes (Option Empty))
    (alternative : Alternative scopes) (member : alternative ∈ solveClause clause)
    (rows : alternative.RParameters) (values : alternative.VParameters) :
    alternative.clause = clause ∧
    clause.Satisfiable (extend Empty.elim (alternative.instantiate rows values)) := by
  unfold solveClause at member
  dsimp only at member
  split at member
  · simp at member
  · obtain ⟨scheme, returned, rfl⟩ := List.mem_map.mp member
    refine ⟨rfl, (CommonEffectPackedClauses.pack_exact clause _).mpr ⟨_, rfl, ?_⟩⟩
    exact CommonEffectPackedClauses.compile_reflects _ _ _
      (CommonEffectPackedClauses.all_parameters_models (pack clause) scheme returned rows values)

private theorem flattened_member {clauses : List (Clause scopes (Option Empty))}
    {alternative : Alternative scopes}
    (member : alternative ∈
      (match clauses.flatMap solveClause with
      | [] => Outcome.rejected
      | first :: rest => Outcome.inferred (first :: rest)).alternatives) :
    alternative ∈ clauses.flatMap solveClause := by
  cases eq : clauses.flatMap solveClause with
  | nil => simp [eq, Outcome.alternatives] at member
  | cons first rest => simpa only [eq, Outcome.alternatives] using member

private theorem normalised_members_hold {formula : Formula scopes (Option Empty)}
    {clauses : List (Clause scopes (Option Empty))}
    (computed : normalise formula = some clauses)
    {alternative : Alternative scopes}
    (member : alternative ∈ clauses.flatMap solveClause)
    (rows : alternative.RParameters) (values : alternative.VParameters) :
    formula.Holds (extend Empty.elim (alternative.instantiate rows values)) := by
  obtain ⟨clause, found, returned⟩ := List.mem_flatMap.mp member
  exact (CommonEffectClauseNormalisation.normalise_exact _ _ computed _).mp
    ⟨clause, found, (solve_clause_members_model _ _ returned rows values).2⟩

/-- No model is inferred on a deferred, rejected, or malformed branch. On
either successful normalisation path every returned alternative is used. -/
theorem infer_members_model (input : Input scopes) (alternative : Alternative scopes)
    (member : alternative ∈ (infer input).alternatives)
    (rows : alternative.RParameters) (values : alternative.VParameters) :
    (raw input).Holds (extend Empty.elim (alternative.instantiate rows values)) := by
  apply (erase_zero_universals_exact _ _).mp
  unfold infer at member
  split at member
  · dsimp only at member
    split at member
    · rename_i clauses computed
      exact normalised_members_hold computed (flattened_member member) rows values
    · split at member
      · rename_i clauses computed
        exact (CommonEffectPreparedGeneration.prepare_exact _ _).mp
          (normalised_members_hold computed (flattened_member member) rows values)
      · simp [Outcome.alternatives] at member
  · simp [Outcome.alternatives] at member

/-- For any resolved recursive input, every returned alternative and every
assignment of its free row and value parameters yields independent typing.
Neither exhaustion of the solver's alternatives nor principality is claimed. -/
theorem resolved_recursive_core_sound676 : ResolvedRecursiveCoreSoundnessI141C675 := by
  intro count input alternative member rows values
  exact (raw_models_exact input _).mp (infer_members_model input alternative member rows values)

end Yulang.I141.C676
