import Yulang.I143CheckedContradiction680
import Yulang.I143AxisFamily680
import Yulang.I143FreeAxisFamily680

namespace Yulang.I143.C680.ContradictionAudit
open Yulang.I142.C677 (Input Declarative)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open Yulang.I141.C675 (Outcome)

def supplied : TyTerm Empty := AnnotatedFamily.ar .bottom .top
def positive : Input 1 := AxisFamily.input 31 supplied .bottom [71]
def negative : Input 1 := AxisFamily.input 31 supplied (.base .bool) [71]
def unresolved : Input 1 := FreeAxisFamily.input 31 0 1

#guard (RecheckReject.resume negative).residual.isSome
#guard match CheckedContradiction.resume negative with | .rejected => true | _ => false
#guard (CheckedContradiction.resume positive).alternatives.length == 1
#guard (CheckedContradiction.resume unresolved).residual.isSome

private def knownBad : Formula 1 (Option Empty) := .core (.tyLe (.base .bool) .bottom)
private def liveDisj : Formula 1 (Option Empty) := .or knownBad (.core .top)
private def stillOpen : Formula 1 (Option Empty) := .core (.tyLe (.var none) .bottom)

theorem known_false : CheckedContradiction.ready knownBad = true := by cbv
theorem respects_disjunction : CheckedContradiction.ready liveDisj = false := by cbv
theorem no_undischarged_variable :
    CheckedContradiction.ready stillOpen = false := by cbv

theorem typed_unresolved : Declarative unresolved (.top,Common.rowEmpty) :=
  (FreeAxisFamily.family_exact 31 0 1 _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 10000000 in
theorem ancestor_empty : (RecheckReject.resume unresolved).alternatives.isEmpty = true := by cbv

theorem final_empty : (CheckedContradiction.resume unresolved).alternatives = [] := by
  unfold CheckedContradiction.resume
  rw [CheckedContradiction.finalise_alternatives]
  exact List.isEmpty_iff.mp ancestor_empty

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => CheckedContradiction.resume) := by
  intro contract
  have ok : unresolved.Admissible := ⟨rfl,by simp [unresolved,FreeAxisFamily.input]⟩
  obtain ⟨a,found,_,_,_⟩ := contract _ unresolved ok _ typed_unresolved
  rw [final_empty] at found
  exact List.not_mem_nil found

end Yulang.I143.C680.ContradictionAudit

#print axioms Yulang.I143.C680.CheckedContradiction.badAtom_never
#print axioms Yulang.I143.C680.CheckedContradiction.badClause_never
#print axioms Yulang.I143.C680.CheckedContradiction.ready_never
#print axioms Yulang.I143.C680.CheckedContradiction.resume_sound
#print axioms Yulang.I143.C680.CheckedContradiction.pending_exact
#print axioms Yulang.I143.C680.CheckedContradiction.rejected_sound
#print axioms Yulang.I143.C680.ContradictionAudit.known_false
#print axioms Yulang.I143.C680.ContradictionAudit.respects_disjunction
#print axioms Yulang.I143.C680.ContradictionAudit.no_undischarged_variable
#print axioms Yulang.I143.C680.ContradictionAudit.still_not_complete
