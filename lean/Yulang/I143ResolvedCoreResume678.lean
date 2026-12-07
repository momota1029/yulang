import Yulang.I142ResolvedCoreSound677

/-! I-143 C678: actual deferred-resume boundary and fixed completeness claim. -/
namespace Yulang.I143.C678

open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Outcome solveClause)
open Core.PresenceGeneration (Comp CompTerm TyTerm extend)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)

variable {scopes : Nat}

/-- Only resolved variables with literally identical binder identities. -/
def reflexiveAtom {α : Type} [DecidableEq α] (s t : TyTerm α) :
    Core.PresenceGeneration.Formula α :=
  match s,t with
  | .var a,.var b => if a=b then .top else .tyLe (.var a) (.var b)
  | s,t => .tyLe s t

theorem reflexiveAtom_exact {α : Type} [DecidableEq α]
    (s t : TyTerm α) (ρ : α → Computation) :
    (reflexiveAtom s t).Holds Common.model ρ ↔ Common.Subtype (s.eval Common.model ρ)
      (t.eval Common.model ρ) := by
  cases s <;> cases t <;> try rfl
  case var.var a b =>
    simp only [reflexiveAtom]
    split
    · rename_i same
      subst b
      exact iff_of_true trivial (Common.subtype_refl _)
    · rfl

def reflexiveCore {α : Type} [DecidableEq α] :
    Core.PresenceGeneration.Formula α → Core.PresenceGeneration.Formula α
  | .tyLe s t => reflexiveAtom s t
  | .and f g => .and (reflexiveCore f) (reflexiveCore g)
  | .or f g => .or (reflexiveCore f) (reflexiveCore g)
  | .existsSlot f => .existsSlot (reflexiveCore f)
  | f => f

theorem reflexiveCore_exact : {α : Type} → (d : DecidableEq α) →
    (f : Core.PresenceGeneration.Formula α) → (ρ : α → Computation) →
    (@reflexiveCore α d f).Holds Common.model ρ ↔ f.Holds Common.model ρ
  | _, _, .top, _ | _, _, .bot, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .tyLe s t, ρ => @reflexiveAtom_exact _ d s t ρ
  | _, d, .and f g, ρ => and_congr (reflexiveCore_exact d f ρ) (reflexiveCore_exact d g ρ)
  | _, d, .or f g, ρ => or_congr (reflexiveCore_exact d f ρ) (reflexiveCore_exact d g ρ)
  | _, d, .existsSlot f, ρ => by
    letI := d
    exact exists_congr (fun c => reflexiveCore_exact inferInstance f (extend ρ c))

def reflexivePass {α : Type} [DecidableEq α] : Formula scopes α → Formula scopes α
  | .core f => .core (reflexiveCore f)
  | .rowLe s t => .rowLe s t
  | .and f g => .and (reflexivePass f) (reflexivePass g)
  | .or f g => .or (reflexivePass f) (reflexivePass g)
  | .existsSlot f => .existsSlot (reflexivePass f)
  | .existsTypes k f => .existsTypes k (reflexivePass f)
  | .forallTypes k f => .forallTypes k (reflexivePass f)

theorem reflexivePass_exact : {α : Type} → (d : DecidableEq α) →
    (f : Formula scopes α) → (ρ : α → Computation) →
    (@reflexivePass scopes α d f).Holds ρ ↔ f.Holds ρ
  | _, d, .core f, ρ => reflexiveCore_exact d f ρ
  | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and f g, ρ => and_congr (reflexivePass_exact d f ρ) (reflexivePass_exact d g ρ)
  | _, d, .or f g, ρ => or_congr (reflexivePass_exact d f ρ) (reflexivePass_exact d g ρ)
  | _, d, .existsSlot f, ρ => by
    letI := d
    exact exists_congr (fun _ => reflexivePass_exact inferInstance f _)
  | _, d, .existsTypes _ f, ρ => by
    letI := d
    exact exists_congr (fun _ => reflexivePass_exact inferInstance f _)
  | _, d, .forallTypes _ f, ρ => by
    letI := d
    exact forall_congr' (fun _ => reflexivePass_exact inferInstance f _)

/-- Internal residual equality means equality of sets of results, never
identity of the formula encoding or an additional solver premise. -/
def SameResidual (first last : Formula scopes (Option Empty)) : Prop :=
  ∀ result : Computation, first.Holds (extend Empty.elim result) ↔
    last.Holds (extend Empty.elim result)

def reduceDeferred (f : Formula scopes (Option Empty)) : Formula scopes (Option Empty) :=
  CommonEffectPolarityElimination.eliminate (reflexivePass f)

theorem reduceDeferred_exact (f : Formula scopes (Option Empty)) :
    SameResidual (reduceDeferred f) f := by
  intro result
  exact (CommonEffectPolarityElimination.eliminate_exact _ _).trans (reflexivePass_exact inferInstance _ _)

private def resumeDeferred (deferred : Formula scopes (Option Empty)) : Outcome scopes :=
  let f := reduceDeferred deferred
  match CommonEffectClauseNormalisation.normalise f with
  | none => .deferred f
  | some clauses =>
    match clauses.flatMap solveClause with
    | [] => .rejected
    | a :: rest => .inferred (a :: rest)

/-- The only outer entry. The deferred payload can only come from the
unchanged C677 infer, not from a caller supplying a formula or a candidate. -/
def resume (input : Input scopes) : Outcome scopes :=
  match infer input with
  | .deferred f => resumeDeferred f
  | actual => actual


/-- The pending payload of the real frozen entry is an exact source residual. -/
theorem actualDeferred_exact (input : Input scopes) (f : Formula scopes (Option Empty))
    (pending : infer input = .deferred f) (result : Computation) :
    f.Holds (extend Empty.elim result) ↔ Declarative input result := by
  unfold infer at pending
  split at pending
  · split at pending
    · dsimp only at pending
      split at pending
      · split at pending <;> cases pending
      · split at pending
        · split at pending <;> cases pending
        · cases pending
          exact (CommonEffectPreparedGeneration.prepare_exact _ _).trans
            ((Yulang.I141.C676.erase_zero_universals_exact _ _).trans
              (Yulang.I142.C677.raw_models_exact142 _ _))
    · cases pending
  · cases pending

/-- If outer resume remains pending, its own payload still characterizes
every declarative result of the input, not just selected ground instances. -/
theorem resumedDeferred_exact (input : Input scopes) (f : Formula scopes (Option Empty))
    (pending : resume input = .deferred f) (result : Computation) :
    f.Holds (extend Empty.elim result) ↔ Declarative input result := by
  unfold resume at pending
  cases hi : infer input with
  | malformedDeclarations => simp [hi] at pending
  | rejected => simp [hi] at pending
  | inferred _ => simp [hi] at pending
  | deferred old =>
    simp only [hi] at pending
    unfold resumeDeferred at pending
    dsimp only at pending
    split at pending
    · cases pending
      exact (reduceDeferred_exact old result).trans (actualDeferred_exact input old hi result)
    · split at pending <;> contradiction

private theorem flattenedResume {clauses : List (Clause scopes (Option Empty))}
    {a : Yulang.I141.C675.Alternative scopes}
    (member : a ∈ (match clauses.flatMap solveClause with
      | [] => Outcome.rejected
      | first :: rest => Outcome.inferred (first :: rest)).alternatives) :
    a ∈ clauses.flatMap solveClause := by
  cases he : clauses.flatMap solveClause with
  | nil => simp [he, Outcome.alternatives] at member
  | cons head tail => simpa only [he, Outcome.alternatives] using member

/-- All actual alternatives recovered on resume satisfy the original
independent typing judgment. Neither a deferred payload nor a case-specific
model can itself be reported as a solved alternative. -/
theorem resume_sound (input : Input scopes) (h : input.Admissible)
    (a : Yulang.I141.C675.Alternative scopes) (member : a ∈ (resume input).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative input (a.instantiate rows values) := by
  unfold resume at member
  cases hentry : infer input with
  | malformedDeclarations => simp [hentry, Outcome.alternatives] at member
  | rejected => simp [hentry, Outcome.alternatives] at member
  | inferred alternatives =>
    exact Yulang.I142.C677.resolved_recursive_core_sound142 _ input h a
      (by simpa only [hentry] using member) rows values
  | deferred f =>
    simp only [hentry] at member
    unfold resumeDeferred at member
    dsimp only at member
    split at member
    · simp [Outcome.alternatives] at member
    · rename_i clauses computed
      obtain ⟨clause, found, returned⟩ := List.mem_flatMap.mp (flattenedResume member)
      have model :=
        (CommonEffectClauseNormalisation.normalise_exact _ _ computed _).mp
          ⟨clause, found, (Yulang.I141.C676.solve_clause_members_model _ _ returned rows values).2⟩
      exact (actualDeferred_exact input f hentry _).mp ((reduceDeferred_exact f _).mp model)

/-- The quantifier shape for outer completeness on the C677 resolved-key
fragment. 'run' names an implementation in the statement; it is not a
field of a source input, an assumed solver success, or a semantic premise. -/
def CompletenessContractI143C678 (run : (count : Nat) → Input count → Outcome count) : Prop :=
  ∀ (count : Nat) (input : Input count), input.Admissible →
    ∀ result : Computation, Declarative input result →
      ∃ a ∈ (run count input).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Comp.le Common.model (a.instantiate rows values) result

/-- The C678 executable candidate is retained with its mixed-pair
counterexample, not asserted as a theorem. A subsequent implementation can
target the same quantified contract without changing this entry. -/
def ResolvedRecursiveCoreCompletenessI143C678 : Prop :=
  CompletenessContractI143C678 (fun _ input => resume input)

end Yulang.I143.C678
