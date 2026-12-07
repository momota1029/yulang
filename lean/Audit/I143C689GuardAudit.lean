import Yulang.I143UnsupportedGrammar689
import Audit.I143C689MinimalUnionFailure
import Audit.I143C689SourceRepair

namespace Yulang.I143.C689.GuardAudit
open Yulang.I143.C687
open MinimalUnionCounterexample (input control)
open UnsupportedGrammar
open Core.PresenceGeneration (extend)
open CommonEffectRequestGeneration (Computation)

def rejectsUpper (i : Yulang.I142.C677.Input s) : Bool :=
  match selected i with
  | none => false
  | some clauses => clauses.any fun clause =>
    (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack clause)).any fun a =>
      match a with
      | .tyLe _ t => !(PresenceGeneratedChildGrammar.upper t)
      | .rowLe _ _ => false

#guard unsupported input
#guard !(rejectsUpper input)
#guard (run input).residual.isSome
#guard (run input).alternatives.isEmpty
#guard (run control).alternatives.length == 1

theorem newly_pending_preserves_model (f : C681.EnvelopeResume.F 1)
    (h : run input = .deferred f) :
    f.Holds (extend Empty.elim MinimalUnionCounterexample.witness) :=
  (residual_exact input f h _).mpr MinimalUnionCounterexample.typed

end Yulang.I143.C689.GuardAudit
#print axioms Yulang.I143.C689.UnsupportedGrammar.alternatives_unchanged
#print axioms Yulang.I143.C689.UnsupportedGrammar.supported_rejection_unchanged
#print axioms Yulang.I143.C689.UnsupportedGrammar.actual_deferral
#print axioms Yulang.I143.C689.UnsupportedGrammar.returned_unchanged_if_supported
#print axioms Yulang.I143.C689.UnsupportedGrammar.residual_exact
#print axioms Yulang.I143.C689.UnsupportedGrammar.sound
#print axioms Yulang.I143.C689.GuardAudit.newly_pending_preserves_model
