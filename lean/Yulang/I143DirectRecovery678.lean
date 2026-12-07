import Yulang.I143ClauseRecovery678

/-! Checked direct-clause recovery through the frozen C677 entry. The
Boolean guard certifies existing solver syntax, not an output supplied
by the caller. This is separate from the actual pending-resume pipeline. -/
namespace Yulang.I143.C678.DirectRecovery

open Yulang.I142.C677 (Input infer raw Declarative)
open Yulang.I141.C675 (Outcome Alternative eraseZeroUniversals solveClause)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectPackedClauses (typeAtoms pack)
open Core.PresenceGeneration (extend)

variable {scopes : Nat}

def atomCheck : PresenceNormalForm.Atom β → Bool
  | .tyLe source target => PresenceGeneratedChildGrammar.lower source &&
      PresenceGeneratedChildGrammar.upper target && (PresenceGeneratedWidth.widthTail source).isNone
  | .rowLe _ _ => true

def clauseCheck (c : Clause scopes (Option Empty)) : Bool :=
  (typeAtoms (pack c)).all atomCheck

theorem clauseCheck_grammar (c : Clause scopes (Option Empty)) (checked : clauseCheck c = true) :
    PresenceGeneratedChildGrammar.GoodAtoms (typeAtoms (pack c)) ∧
      PresenceGeneratedWidth.WidthAtoms (typeAtoms (pack c)) := by
  refine ⟨?_,?_⟩
  · intro a mem
    have claim := List.all_eq_true.mp checked a mem
    cases a with
    | rowLe => trivial
    | tyLe s t =>
      exact (Bool.and_eq_true_iff.mp claim).1 |> Bool.and_eq_true_iff.mp
  · intro s t mem tail eq
    have claim := List.all_eq_true.mp checked (.tyLe s t) mem
    have no := (Bool.and_eq_true_iff.mp claim).2
    change (PresenceGeneratedWidth.widthTail s).isNone = true at no
    simp [eq] at no

theorem infer_direct_members (input : Input scopes) (well : input.declarations.wellKinded = true)
    (distinct : (input.declarations.map CommonEffectRequestGeneration.Declaration.key).Nodup)
    (clauses : List (Clause scopes (Option Empty)))
    (computed : CommonEffectClauseNormalisation.normalise (eraseZeroUniversals (raw input)) = some clauses) :
    (infer input).alternatives = clauses.flatMap solveClause := by
  unfold infer
  simp only [well, distinct, ↓reduceIte, computed]
  cases clauses.flatMap solveClause <;> simp [Outcome.alternatives]

/-- Actual direct inference represents a declared result when its actual
normalized clauses pass the finite syntax guard. This theorem does not
claim every valid AST takes this checked direct branch. -/
theorem infer_direct_recovers (input : Input scopes) (well : input.declarations.wellKinded = true)
    (distinct : (input.declarations.map CommonEffectRequestGeneration.Declaration.key).Nodup)
    (clauses : List (Clause scopes (Option Empty)))
    (computed : CommonEffectClauseNormalisation.normalise (eraseZeroUniversals (raw input)) = some clauses)
    (checked : clauses.all clauseCheck = true)
    (out : Computation) (typed : Declarative input out) :
    ∃ a ∈ (infer input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have model := (Yulang.I141.C676.erase_zero_universals_exact (raw input) (extend Empty.elim out)).mpr
    ((Yulang.I142.C677.raw_models_exact142 input out).mpr typed)
  obtain ⟨c, mem, held⟩ :=
    (CommonEffectClauseNormalisation.normalise_exact _ _ computed _).mpr model
  have shape := clauseCheck_grammar c (List.all_eq_true.mp checked c mem)
  obtain ⟨a,returned,rows,values,relation⟩ :=
    ClauseRecovery.solveClause_recovers_normal c out held shape.1 shape.2
  rw [infer_direct_members input well distinct clauses computed]
  exact ⟨a,List.mem_flatMap.mpr ⟨c,mem,returned⟩,rows,values,relation⟩

end Yulang.I143.C678.DirectRecovery
