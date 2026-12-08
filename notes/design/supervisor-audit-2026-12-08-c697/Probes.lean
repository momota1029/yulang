import Yulang.I145RestrictedHandlerRowsC697
import Yulang.I145DataControlsC697

/-! Independent checks of the callback example and the shared residual row.
The row denotations here are mathematical witnesses for the review. -/
namespace C697Audit

open Yulang
open Yulang.I144
open Yulang.I145.C696.Structural (CandidateF)
open Yulang.I145.C697
open Yulang.I145.C697.Tail (fixedArity singleton)
open Yulang.I145.C697.Tail.Actual (selected target unitCenter)
open Common CommonSignedRows

/-- The actual C696 and C697 fragment predicates differ on the callback. -/
theorem callbackMembership : CandidateF selected ∧ ¬ ActionScope.Proposed selected := by
  decide +kernel

/-- The C685 handler that returns its continuation is outside CandidateF. -/
theorem escapingContinuationExcluded :
    ¬ CandidateF (Yulang.I145.C696.Controls.ground Yulang.I143.C682.Actual.actual) := by
  decide +kernel

/-- The full handler from the C694 audit's nested-arrow endpoint probe. -/
def c694Nested : C690.Fragment.Program 1 1 :=
  let arrow (t : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 1)) :=
    Core.PresenceGeneration.TyTerm.arrow t .empty (.base .unit) .empty
  let x : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
  let decl : CommonEffectRequestGeneration.Declaration Empty :=
    ⟨1, 82, [], arrow (arrow (.pair x (arrow x))), .base .unit⟩
  .ground ⟨[decl], [], .handler .all 0 (.request 0 (.lam (.lit .unit)))
    (.lam (.lit .unit)) (.var 0)⟩

/-- The C694 nested-arrow endpoint input loses membership in C696. -/
theorem nestedArrowExcluded :
    C690.Fragment.F c694Nested ∧ ¬ CandidateF c694Nested := by
  decide +kernel

/-- The callback slice can be described by a single shared tail and an
operation head interpreted as the whole set of capturable occurrences. -/
theorem sharedTail (r s : Row) :
    C690.Interface.Typed selected unitCenter (target r s) ↔
      ∃ e : Row, rowLe r (rowJoin (Tail.allHandled [71]) e) ∧ rowLe e s := by
  rw [Tail.Actual.actual_row_slice]
  constructor
  · intro bound
    exact ⟨commonResidual [71] r,
      (Tail.residual_iff_join [71] r _).mp (rowLe_refl _), bound⟩
  · rintro ⟨e, input, output⟩ p residual
    exact output p ((Tail.residual_iff_join [71] r e).mpr input p residual)

/-- In each fixed scope, the ordinary named head suffices for the same
shared-tail description. The restriction is on the input row only. -/
theorem namedHeadAtFixedArity (n : Nat) (r s : Row) (scope : fixedArity n r) :
    C690.Interface.Typed selected unitCenter (target r s) ↔
      rowLe r (rowJoin ((commonAlgebra n).head 71) s) := by
  rw [Tail.Actual.actual_row_slice]
  exact Tail.finite_name_exact n 71 r s scope

/-- A same-key occurrence protected at even one boundary propagates. -/
theorem protectedOccurrencePropagates :
    ¬ C690.Interface.Typed selected unitCenter
      (target (singleton (71, [1])) rowEmpty) := by
  intro typed
  have bound := (Tail.Actual.actual_row_slice _ _).mp typed
  exact bound (71, [1]) ⟨rfl, fun h => by
    have zero := h.2 (1 : Int) (by simp)
    contradiction⟩

/-- Widening to the protected occurrence itself makes the output legal. -/
theorem protectedOccurrenceCanEscape :
    C690.Interface.Typed selected unitCenter
      (target (singleton (71, [1])) (singleton (71, [1]))) :=
  (Tail.Actual.actual_row_slice _ _).mpr (fun _ h => h.1)

#guard decide (CandidateF selected)
#guard !decide (ActionScope.Proposed selected)
#print axioms callbackMembership
#print axioms escapingContinuationExcluded
#print axioms nestedArrowExcluded
#print axioms sharedTail
#print axioms namedHeadAtFixedArity
#print axioms protectedOccurrencePropagates
#print axioms protectedOccurrenceCanEscape

end C697Audit
