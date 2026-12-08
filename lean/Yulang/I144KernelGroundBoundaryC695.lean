import Yulang.I144PendingWitnessC695

/-! The original C677 inference and C678 resumption actually defer this
authored AST. Proof-producing cbv handles the well-founded preprocessing;
the result is not merely an executable guard. -/
namespace Yulang.I144.C695.KernelBoundary
open Yulang.I142.C677 (Input infer raw Declarative)
open Yulang.I143.C678 (resume reduceDeferred)
open Yulang.I141.C675 (eraseZeroUniversals solveClause Outcome)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectPreparedGeneration (prepare)
open CommonEffectRequestGeneration (Computation)
open C690.Fragment (Program)
open C690.Interface (Admissible Residual)
open NestedFinite (input program)

def anf := eraseZeroUniversals (raw input)

theorem initial_none : normalise anf = none := rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem prepared_none : normalise (prepare anf) = none := by cbv

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem resumed_none : normalise (reduceDeferred (prepare anf)) = none := by cbv

theorem admissible_input : input.Admissible :=
  of_decide_eq_true (inst := C690.EntryPoint.admitted _) (by decide)

theorem initial_infer_pending : infer input = .deferred (prepare anf) := by
  have h : eraseZeroUniversals (raw input) = anf := rfl
  simp only [infer,admissible_input.1,admissible_input.2,ite_true,h,initial_none,prepared_none]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem actual_resume_pending : resume input = .deferred (reduceDeferred (prepare anf)) := by
  unfold resume
  rw [initial_infer_pending]
  cbv

def exactOriginal : Residual program :=
  .ground (reduceDeferred (prepare anf))
    (fun out => Yulang.I143.C678.resumedDeferred_exact input _ actual_resume_pending out)

theorem actual_begin : legacy program = .deferred exactOriginal := by
  change legacy (.ground (n := 1) input) = .deferred exactOriginal
  have yes : C690.Fragment.test (Program.ground (n := 1) input) = true := NestedFinite.inside
  simp only [legacy,yes,ite_true,C690.EntryPoint.beginGround,dite_eq_left admissible_input]
  split
  · rename_i a as wrong
    rw [actual_resume_pending] at wrong
    contradiction
  · rename_i f old
    have same := Outcome.deferred.inj (old.symm.trans actual_resume_pending)
    subst f
    rfl
  · rename_i never notPending
    exact (notPending _ actual_resume_pending).elim

theorem actual_run : run program = .kept (.deferred exactOriginal) := by
  have no : (C690.Fragment.test program && Yulang.I143.C687.LiteralCallReject.check input) = false := by decide
  exact preserved_residual_from_actual input exactOriginal actual_begin no
    (by simp [C694.ArrowPilot.prepare,NestedFinite.unsupported])

theorem actual_pending_no_output :
    (run program).remaining = some exactOriginal ∧ (run program).plans = []
      ∧ (run program).rejects = false := by rw [actual_run]; exact ⟨rfl,rfl,rfl⟩

theorem actual_models_nonempty : ∃ c : Computation, exactOriginal.Holds () c :=
  let ⟨out,t⟩ := NestedFinite.input_typed
  ⟨out,(C690.Rejection.deferred_models exactOriginal () out).mpr t⟩

end Yulang.I144.C695.KernelBoundary
