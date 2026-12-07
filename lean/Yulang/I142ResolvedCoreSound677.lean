import Yulang.I142ResolvedCore677
import Yulang.I141ResolvedCoreSound676

/-! I-142: proof of the already-published C677 contract. -/
namespace Yulang.I142.C677
open Yulang.I141.C675 (Alternative Outcome solveClause eraseZeroUniversals)
open Core.PresenceGeneration (CompTerm TyTerm extend)
open CommonEffectRequestGeneration (Computation RowExpr)
open CommonEffectFormula (Formula Scheme)
open CommonEffectRecursiveSource (Binding BindingTyping SemanticSignature)
open CommonEffectRecursiveGeneration (ContextRel EnvRel)
open CommonEffectClauses (Clause)
open CommonEffectClauseNormalisation (normalise)

variable {scopes : Nat}

private theorem external_scheme_exact (sigs : List SemanticSignature)
    (entry : External) (result out : Computation) :
    (entry.scheme (scopes := scopes)).Holds (extend (extend Empty.elim result) out) ↔
      BindingTyping (scopes := scopes) sigs (.mono (entry.eval scopes)) out := by
  let ρ := extend (extend Empty.elim result) out
  change (Common.Subtype ((entry.value.rename (fun e => Empty.elim e)).eval Common.model ρ) out.1 ∧
    Common.rowLe ((RowExpr.heads (scopes := scopes) entry.immediate).eval ρ) out.2) ↔ _
  have hvalue : (entry.value.rename (fun e => Empty.elim e)).eval Common.model ρ =
      entry.value.eval Common.model Empty.elim := by
    rw [TyTerm.eval_rename]
    have henv : (ρ ∘ (fun e : Empty => Empty.elim e)) =
        (Empty.elim : Empty → Computation) := by
      funext e
      exact e.elim
    rw [henv]
  rw [hvalue, RowExpr.eval_heads]
  constructor
  · intro h
    exact .mono h
  · intro h
    cases h with
    | mono lower => exact lower

/-- The effectful monomorphic source context is equivalent to the generated
scheme context, even with arbitrary result-slot content. -/
theorem external_context_related (sigs : List SemanticSignature)
    (entries : List External) (result : Computation) :
    EnvRel (scopes := scopes) sigs (extend Empty.elim result)
      (entries.map External.scheme)
      (entries.map (fun entry => Binding.mono (entry.eval scopes))) := by
  induction entries with
  | nil => exact EnvRel.nil _ _
  | cons entry rest ih =>
    exact ih.cons (external_scheme_exact sigs entry result)

/-- This statement relates the real syntax context, not a caller-supplied
compatibility premise, to the independent rules and original AST. -/
theorem raw_models_exact142 (input : Input scopes) (result : Computation) :
    (raw input).Holds (extend Empty.elim result) ↔ Declarative input result := by
  have related : ContextRel (declaredSignatures input)
      (CommonEffectDeclarationInterpretation.renameAll some input.declarations)
      (extend Empty.elim result) (syntaxContext input) (declaredContext input) := by
    refine ⟨?_, external_context_related _ _ _⟩
    rw [CommonEffectDeclarationInterpretation.interpretAll_rename]
    rfl
  exact CommonEffectRecursiveExact.generate_recursive_effect_exact
    _ input.body.embed _ _ _ (CompTerm.var none) related

private theorem flattened {clauses : List (Clause scopes (Option Empty))}
    {a : Alternative scopes}
    (member : a ∈ (match clauses.flatMap solveClause with
      | [] => Outcome.rejected
      | first :: rest => Outcome.inferred (first :: rest)).alternatives) :
    a ∈ clauses.flatMap solveClause := by
  cases eq : clauses.flatMap solveClause with
  | nil => simp [eq, Outcome.alternatives] at member
  | cons first rest => simpa only [eq, Outcome.alternatives] using member

private theorem normalModels {formula : Formula scopes (Option Empty)}
    {clauses : List (Clause scopes (Option Empty))}
    (computed : normalise formula = some clauses) {a : Alternative scopes}
    (member : a ∈ clauses.flatMap solveClause)
    (rows : a.RParameters) (values : a.VParameters) :
    formula.Holds (extend Empty.elim (a.instantiate rows values)) := by
  obtain ⟨clause, found, returned⟩ := List.mem_flatMap.mp member
  exact (CommonEffectClauseNormalisation.normalise_exact _ _ computed _).mp
    ⟨clause, found,
      (Yulang.I141.C676.solve_clause_members_model _ _ returned rows values).2⟩

/-- The actual result list can only be reached through both input checks,
and every fully solved alternative satisfies the original source formula. -/
theorem infer_members_checked_models142 (input : Input scopes) (a : Alternative scopes)
    (member : a ∈ (infer input).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    input.Admissible ∧ (raw input).Holds (extend Empty.elim (a.instantiate rows values)) := by
  unfold infer at member
  split at member
  · rename_i distinct
    split at member
    · rename_i kinded
      refine ⟨⟨kinded, distinct⟩, (Yulang.I141.C676.erase_zero_universals_exact _ _).mp ?_⟩
      dsimp only at member
      split at member
      · rename_i clauses computed
        exact normalModels computed (flattened member) rows values
      · split at member
        · rename_i clauses computed
          exact (CommonEffectPreparedGeneration.prepare_exact _ _).mp
            (normalModels computed (flattened member) rows values)
        · simp [Outcome.alternatives] at member
    · simp [Outcome.alternatives] at member
  · simp [Outcome.alternatives] at member

/-- Soundness of the exact C677 frozen entry. The returned schemes are
quantified over all free parameters, not only the audit's concrete inputs. -/
theorem resolved_recursive_core_sound142 : ResolvedRecursiveCoreSoundnessI142C677 := by
  intro count input admissible a member rows values
  exact (raw_models_exact142 input _).mp
    (infer_members_checked_models142 input a member rows values).2

end Yulang.I142.C677
