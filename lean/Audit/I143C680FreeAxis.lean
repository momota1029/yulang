import Yulang.I143FreeAxisFamily680

namespace Yulang.I143.C680.FreeAxisAudit
open Yulang.I143.C679
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation)
open FreeAxisFamily (input unitTy row)
open LetEta (pure comp_refl)
open OrderedArrowMeet (envelope)

def distinctDomain : Input 1 := input 31 1 1
def bothDistinct : Input 1 := input 31 1 0
def identified : Input 1 := input 31 0 1

#guard (infer distinctDomain).residual.isSome
#guard (Combined.resume distinctDomain).residual.isSome
#guard !(SymbolicResume.check distinctDomain)
#guard AxisResume.check distinctDomain
#guard (AxisResume.resume distinctDomain).alternatives.length == 1
#guard !(AxisResume.resume distinctDomain).residual.isSome
#guard (AxisResume.resume bothDistinct).alternatives.length == 1
#guard (AxisResume.resume identified).residual.isSome
#guard (AxisResume.resume identified).alternatives.isEmpty

def least : Computation := pure (envelope Common.rowEmpty (row 31) unitTy)

theorem least_typed : Declarative distinctDomain least :=
  (FreeAxisFamily.distinct_least 31 1 1 (by decide) _).mpr (comp_refl _)

theorem formerly_real_constraint_mutated : Declarative identified (.top,Common.rowEmpty) :=
  (FreeAxisFamily.family_exact 31 0 1 _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 12500000 in
theorem actual_certificate : AxisResume.check distinctDomain = true := by cbv

theorem all_results (out : Computation) (typed : Declarative distinctDomain out) :
    ∃ a ∈ (AxisResume.resume distinctDomain).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  ResidualStage.check_readback (AxisResume.stage 1) distinctDomain actual_certificate out typed

theorem least_result :
    ∃ a ∈ (AxisResume.resume distinctDomain).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) least :=
  all_results least least_typed

end Yulang.I143.C680.FreeAxisAudit

#print axioms Yulang.I143.C680.OrderedArrowMeet.meet_ordered
#print axioms Yulang.I143.C680.OrderedArrowMeet.actual_pair_join
#print axioms Yulang.I143.C680.OrderedArrowMeet.universal
#print axioms Yulang.I143.C680.OrderedArrowMeet.attained
#print axioms Yulang.I143.C680.AxisDichotomy.not_common_domain
#print axioms Yulang.I143.C680.AxisDichotomy.repeating_no_finite_tests
#print axioms Yulang.I143.C680.AxesUpper.Envelope.lower_exact
#print axioms Yulang.I143.C680.AxesUpper.recogniseEnvelope_exact
#print axioms Yulang.I143.C680.FreeAxisFamily.family_exact
#print axioms Yulang.I143.C680.FreeAxisFamily.distinct_least
#print axioms Yulang.I143.C680.FreeAxisFamily.shared_no_finite_checker
#print axioms Yulang.I143.C680.FreeAxisAudit.least_typed
#print axioms Yulang.I143.C680.FreeAxisAudit.formerly_real_constraint_mutated
#print axioms Yulang.I143.C680.FreeAxisAudit.actual_certificate
#print axioms Yulang.I143.C680.FreeAxisAudit.all_results
#print axioms Yulang.I143.C680.FreeAxisAudit.least_result
