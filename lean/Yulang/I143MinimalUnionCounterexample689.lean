import Yulang.I143NotJustLeastWitness689

/-! A one-leaf regression for the frozen resolved solver: the same
shallow arm legally resumes with bool at a bool ∪ int family. The
unconditional statements here establish well-formed source typing
and existence of a normalized-clause model; the executable audit
separately observes the frozen result and first empty candidate stage. -/
namespace Yulang.I143.C689.MinimalUnionCounterexample
open Yulang.I143.C687
open Common (Ty)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (TyTerm extend)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative raw infer)

def argTerm : TyTerm Empty := .union (.base .bool) (.base .int)
def v : Ty := .union (.base .bool) (.base .int)
def source := PendingInterval.author ⟨⟨0,0⟩,.bool⟩
def input : Input 1 := ⟨[FixedSend.operation 71 argTerm],[],source⟩
def control : Input 1 := ⟨[FixedSend.operation 71 (.base .bool)],[],source⟩
def witness : Computation := LiteralResume.minimum 71 v

theorem well_kind : input.Admissible := ⟨rfl,by decide⟩

theorem typed : Declarative input witness := by
  have left : Common.Subtype (.base .bool) v :=
    ((Common.common_union_is_join (.base .bool) (.base .int) v).mp (Common.subtype_refl _)).1
  change Typing [CommonEffectDeclarationInterpretation.interpret Empty.elim (FixedSend.operation 71 argTerm)] []
    (LiteralResume.lambda 0 0 .bool) witness
  rw [FixedSend.interpret]
  exact (LiteralResume.lambda_exact _ 0 0 71 71 v v rfl rfl .bool _).mpr ⟨left,C679.LetEta.comp_refl _⟩

theorem raw_witness : (raw input).Holds (extend Empty.elim witness) :=
  (Yulang.I142.C677.raw_models_exact142 input _).mpr typed

def formula := Yulang.I141.C675.eraseZeroUniversals (raw input)

theorem normalized_input_has_model : formula.Holds (extend Empty.elim witness) :=
  (Yulang.I141.C676.erase_zero_universals_exact _ _).mpr raw_witness

def rejected (i : Input 1) : Bool :=
  match infer i with
  | .rejected => true
  | _ => false

def normalized_trace : Option (List (Nat × Nat)) :=
  (CommonEffectClauseNormalisation.normalise formula).map fun clauses =>
    clauses.map fun clause =>
      let atoms := CommonEffectPackedClauses.pack clause
      ((CommonRowHeadSolver.solve (Yulang.I141.C675.flatProblem atoms)).length,
        (CommonEffectPackedClauses.solve atoms).length)

theorem contradiction_if_frozen_rejects (h : infer input = .rejected) :
    ¬ C678.ResolvedRecursiveCoreCompletenessI143C678 := by
  intro full
  obtain ⟨a,mem,_⟩ := full 1 input well_kind witness typed
  have none : C678.resume input = .rejected := by simp [C678.resume,h]
  simp [none,Yulang.I141.C675.Outcome.alternatives] at mem

theorem rejected_when_normalized_empty (i : Input s) (ad : i.Admissible)
    (clauses : List (CommonEffectClauses.Clause s (Option Empty)))
    (stage : CommonEffectClauseNormalisation.normalise (Yulang.I141.C675.eraseZeroUniversals (raw i)) =
      some clauses) (empty : clauses.flatMap Yulang.I141.C675.solveClause = []) :
    infer i = .rejected := by
  simp only [infer,ite_eq_left ad.2,ite_eq_left ad.1,stage,empty]

theorem rejected_flag_exact (i : Input 1) : rejected i = true ↔ infer i = .rejected := by
  cases h : infer i <;> simp [rejected,h]

end Yulang.I143.C689.MinimalUnionCounterexample
