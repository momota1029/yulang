import Yulang.I143ScopedResumeTrial678

namespace Yulang.I143.C678.ScopedTrial.Mirror

open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)

private def echo : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def signature := CommonEffectDeclarationInterpretation.interpret Empty.elim echo
private def echoRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def requestResult : Computation := (.base .bool, echoRow)

def input : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 1) (.var 0))⟩
def result : Computation := (.top, echoRow)

#guard (infer input).residual.isSome
#guard (resume input).residual.isSome
#guard (resume input).alternatives.isEmpty

private theorem refl (c : Computation) : Comp.le Common.model c c :=
  ⟨Common.subtype_refl _, Common.rowLe_refl _⟩

/-- Same source roles and scopes as the recovered C678 control; only the
two ordered components of the pair have been exchanged. -/
theorem declared : Declarative input result := by
  change Typing [signature] [] _ result
  let k (locals : Fin signature.locals → Common.Ty) :=
    Comp.arrow Common.model (Comp.pure Common.model (signature.output locals)) requestResult
  let arm (locals : Fin signature.locals → Common.Ty) :=
    Comp.pure Common.model (Common.pair (k locals) (signature.input locals))
  refine .handler (signature := signature) (input := requestResult)
    (returned := Comp.pure Common.model (.base .bool))
    (operated := arm) rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine .request (signature := signature) (locals := fun _ => .base .bool)
      (payloadRow := Common.rowEmpty) rfl (.lit (refl _)) (Common.subtype_refl _) ?_
    intro o ho
    exact ho.elim False.elim (fun h => h.elim id False.elim)
  · exact .var rfl (.mono (refl _))
  · intro locals
    refine .pair (a := Comp.pure Common.model (k locals))
      (b := Comp.pure Common.model (signature.input locals)) (.var rfl (.mono (refl _)))
      (.var rfl (.mono (refl _))) ?_
    exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim False.elim⟩
  · intro _
    exact CommonEffectTypeNormalisation.subtype_top _
  · intro _ o ho
    rcases ho with kept | empty | empty
    · exact kept.1
    · exact empty.elim
    · exact empty.elim

/-- Independent source typing and actual empty runtime observation above
obstruct global completeness of the second executable trial as well. -/
theorem obstructs (empty : (resume input).alternatives.isEmpty = true) :
    ¬ CompletenessContractI143C678 (fun _ i => resume i) := by
  intro covers
  have admissible : input.Admissible := by
    unfold Input.Admissible input
    decide +kernel
  obtain ⟨a,found,_⟩ := covers 1 input admissible result declared
  cases h : (resume input).alternatives with
  | nil => simp [h] at found
  | cons a rest => simp [h] at empty

/-- Algebraic ingredient for the next revision. This is not wired into
the frozen second trial's recognizer. All continuation rows stay literal. -/
theorem mirrored_extrema (incoming outgoing : Common.Row) (b out : Common.Ty) :
    (∀ a : Common.Ty, Common.Subtype (Common.pair (Common.arrow a incoming b outgoing) a) out) ↔
      Common.Subtype (Common.pair (Common.arrow .bottom incoming b outgoing) .top) out := by
  apply PairVariance.independent_pair_extrema (fun a => Common.arrow a incoming b outgoing)
    (fun a => a) .bottom .top _ CommonEffectTypeNormalisation.subtype_top out
  intro a
  exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨CommonEffectTypeNormalisation.bottom_subtype _, Common.rowLe_refl _,
      Common.subtype_refl _, Common.rowLe_refl _⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_empty : (resume input).alternatives.isEmpty = true := by
  cbv

theorem trial_refuted : ¬ CompletenessContractI143C678 (fun _ i => resume i) :=
  obstructs actual_empty

end Yulang.I143.C678.ScopedTrial.Mirror

#print axioms Yulang.I143.C678.ScopedTrial.Mirror.declared
#print axioms Yulang.I143.C678.ScopedTrial.Mirror.obstructs
#print axioms Yulang.I143.C678.ScopedTrial.Mirror.mirrored_extrema
#print axioms Yulang.I143.C678.ScopedTrial.Mirror.actual_empty
#print axioms Yulang.I143.C678.ScopedTrial.Mirror.trial_refuted
