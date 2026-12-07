import Yulang.I143ClosedResume683

namespace Yulang.I143.C683.RewriteAudit

open Yulang.Core.PresenceGeneration (TyTerm)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Outcome Alternative)

def hole : TyTerm (Empty ⊕ Fin 2) := .var (.inr 0)
def labelDefault : TyTerm (Empty ⊕ Fin 2) := .recordDefault 8 .exactEmpty hole
theorem keeps_closed_fallback :
    (ClosedRewrite.Shape.parse labelDefault).isSome = true := by cbv

theorem neither_endpoint_erased :
    (ClosedRewrite.detect labelDefault labelDefault).isNone = true := by cbv

theorem settled_unchanged {s : Nat} (i : Input s)
    (fixed : ∀ f, ClosedResume.base i ≠ .deferred f) :
    ClosedResume.resume i = ClosedResume.base i := by
  unfold ClosedResume.resume
  split
  · rename_i h
    exact False.elim (fixed _ h)
  · rfl

end Yulang.I143.C683.RewriteAudit

#print axioms Yulang.I143.C683.ClosedRewrite.Shape.encode_exact
#print axioms Yulang.I143.C683.ClosedRewrite.Shape.extreme_exact
#print axioms Yulang.I143.C683.ClosedRewrite.Atom.exact
#print axioms Yulang.I143.C683.ClosedRewrite.detect_exact
#print axioms Yulang.I143.C683.ClosedRewrite.pass_exact
#print axioms Yulang.I143.C683.ClosedResume.sound
#print axioms Yulang.I143.C683.ClosedResume.pending_exact
#print axioms Yulang.I143.C683.ClosedResume.readback
#print axioms Yulang.I143.C683.ClosedResume.rejected_sound
#print axioms Yulang.I143.C683.RewriteAudit.keeps_closed_fallback
#print axioms Yulang.I143.C683.RewriteAudit.neither_endpoint_erased
#print axioms Yulang.I143.C683.RewriteAudit.settled_unchanged
