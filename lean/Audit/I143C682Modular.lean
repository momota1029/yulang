import Yulang.I143ModularEnvelope682
import Audit.I143C682Nested

namespace Yulang.I143.C682.ModularAudit

open ModularEnvelope (Envelope template)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (unitTy row)

private abbrev zero := Common.rowEmpty

def head : NestedEnvelope.Template (Fin 2) :=
  .fn (.fn (.hole 0) zero (.hole 0) zero) zero (.hole 0) zero

def fields : Envelope (Fin 2) :=
  (template (.hole 0)).defaultOther 8 1 (by decide) (fun e => e 1)

def response : Envelope (Fin 2) := (template head).fn fields zero zero

def returned : Envelope (Fin 2) := response.fn (template (.fixed unitTy)) zero (row 31)

def expected : Computation := (returned.upper,zero)

/-- The new still-deferred concrete AST has an exact least typing,
independently of the solver. Its missing step is implementation. -/
theorem boundary_exact (out : Computation) :
    Declarative NestedAudit.dayBoundary out ↔ Comp.le Common.model expected out := by
  refine (Actual.family 31 NestedAudit.defaultResponse out).trans ?_
  change (∀ ls, Common.Subtype (returned.value ls) out.1) ↔ _
  exact (returned.isLeastUpper out.1).trans ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

theorem boundary_least : Declarative NestedAudit.dayBoundary expected :=
  (boundary_exact expected).mpr (C679.LetEta.comp_refl expected)

theorem top_fallback_not_valid_for_exactEmpty (l : Nat) :
    ¬ Common.Subtype (Common.recordDefault l Common.exactEmpty .top)
      (Common.recordDefault l Common.exactEmpty (.base .bool)) := by
  intro h
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have h' := (CommonFinite.producerLeAt_iff_probe _ _ _).mp (h 1 0) e (.field l (.base .bool)) (by
    change CommonFinite.ProbeAt Common.rowLe 0 e (.recordDefault l .exactEmpty (.base .bool)) (.field l (.base .bool))
    simp [CommonFinite.ProbeAt,CommonFinite.ProbeStep,CommonFinite.MaskedProbeStep])
  change CommonFinite.ProbeAt Common.rowLe 0 e (.recordDefault l .exactEmpty .top) (.field l (.base .bool)) at h'
  simp [CommonFinite.ProbeAt,CommonFinite.ProbeStep,CommonFinite.MaskedProbeStep] at h'

end Yulang.I143.C682.ModularAudit

#print axioms Yulang.I143.C682.FlatRecord.field_mask
#print axioms Yulang.I143.C682.FlatRecord.optional_mask
#print axioms Yulang.I143.C682.FlatRecord.source
#print axioms Yulang.I143.C682.FlatRecord.target
#print axioms Yulang.I143.C682.FlatRecord.finite_replace
#print axioms Yulang.I143.C682.FlatRecord.concrete_lower
#print axioms Yulang.I143.C682.FlatRecord.concrete_upper
#print axioms Yulang.I143.C682.FlatDefault.finite_width
#print axioms Yulang.I143.C682.FlatDefault.positive_depth
#print axioms Yulang.I143.C682.FlatDefault.concrete_width
#print axioms Yulang.I143.C682.FlatDefault.fallback_irrelevant
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.fn
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.defaultOther
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.isGreatestLower
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.isLeastUpper
#print axioms Yulang.I143.C682.ModularAudit.boundary_exact
#print axioms Yulang.I143.C682.ModularAudit.boundary_least
#print axioms Yulang.I143.C682.ModularAudit.top_fallback_not_valid_for_exactEmpty
