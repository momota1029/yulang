import Yulang.I144GroundPlusFrontC693

namespace Yulang.I144.C693.GroundSchema.Plus.Controls
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open C690.HandlerComposition (joinArms operation returns)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input External)
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (pure comp_refl)

def saved : External := ⟨.base .int,[77]⟩
def input : Input 1 := ⟨[EchoApply.declaration],[saved],.handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.lit .unit) (.var 2))⟩
def program : Program 1 1 := .ground input

def mutated : Input 1 := ⟨[EchoApply.declaration],[saved],.handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 0) (.app (.var 1) (.var 0)))⟩
def mutation : Program 1 1 := .ground mutated

def ctx : List (Binding 1) := [.mono (saved.eval 1)]
def returned : Computation := pure (.base .bool)
def operated : Computation := (Common.model.pair (.base .unit) (.base .int),(saved.eval 1).2)
def result : Computation := joinArms EchoApply.sig EchoApply.minimum returned operated

theorem typed (v : Valuation program) : Typed program v result := by
  let Sig := [EchoApply.sig]
  have actT : Typing Sig ctx (.request 0 (.lit .bool)) EchoApply.minimum :=
    C690.CaptureTransport.closed_weakening EchoApply.requested ctx
  have ret : Typing Sig (returns ctx EchoApply.minimum) (.var 0) returned := .var rfl (.mono (comp_refl _))
  have opT (locals : Fin EchoApply.sig.locals → Common.Ty) :
      Typing Sig (operation ctx EchoApply.sig locals EchoApply.minimum) (.pair (.lit .unit) (.var 2)) operated := by
    have tail : Typing Sig (operation ctx EchoApply.sig locals EchoApply.minimum) (.var 2) (saved.eval 1) :=
      .var rfl (.mono (comp_refl _))
    exact .pair (.lit (comp_refl (pure (.base .unit)))) tail
      ⟨Common.subtype_refl _,fun _ ev => ev.elim False.elim id⟩
  exact .handler (operated := fun _ => operated) (signature := EchoApply.sig) rfl rfl actT ret opT
    (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)

theorem inside : F program := by decide
theorem layout_supported : supported input = true := rfl
theorem formerly_unsupported : safeHandlers input = false := rfl

theorem actual_principal :
    ∃ a ∈ (run program).plans, ∀ v out, Typed program v out ↔ a.Up v out :=
  Plus.actual_principal input inside layout_supported ⟨(),result,typed ()⟩

theorem actual_new_plan : ∃ p, run program = .guarded input p := by
  have no : (GroundSchema.run program).rejects = false := by
    apply Bool.eq_false_iff.mpr
    exact fun bad => GroundSchema.rejects_safe _ _ bad () result (typed ())
  exact Plus.actual_added_plan input inside formerly_unsupported layout_supported no

theorem mutated_is_in_F : F mutation := by decide

theorem mutation_keeps_previous : run mutation = GroundSchema.run mutation :=
  inherited_unsupported mutated rfl

theorem original_echo_supported :
    supported Yulang.I143.C687.EchoApply.input = true := rfl

def mutationResult : Computation :=
  (.top,Common.rowJoin (CommonSignedRows.commonResidual [EchoApply.key] EchoApply.minimum.2)
    (Common.rowJoin returned.2 (Common.rowJoin Common.rowEmpty EchoApply.minimum.2)))

theorem mutation_typed (v : Valuation mutation) : Typed mutation v mutationResult := by
  let Sig := [EchoApply.sig]
  let r := GroundSchema.declaration EchoApply.declaration
  have actT : Typing Sig ctx (.request 0 (.lit .bool)) EchoApply.minimum :=
    C690.CaptureTransport.closed_weakening EchoApply.requested ctx
  have ret : Typing Sig (returns ctx EchoApply.minimum) (.var 0) returned := .var rfl (.mono (comp_refl _))
  let operationResult := fun locals : Fin EchoApply.sig.locals → Common.Ty =>
    C690.FamilySemantics.productComp (pure (EchoApply.sig.input locals)) EchoApply.minimum
  have body (locals : Fin EchoApply.sig.locals → Common.Ty) :
      Typing Sig (operation ctx EchoApply.sig locals EchoApply.minimum)
        (.pair (.var 0) (.app (.var 1) (.var 0))) (operationResult locals) := by
    have head : Typing Sig (operation ctx EchoApply.sig locals EchoApply.minimum) (.var 0)
        (pure (EchoApply.sig.input locals)) := .var rfl (.mono (comp_refl _))
    have call : Typing Sig (operation ctx EchoApply.sig locals EchoApply.minimum) (.app (.var 1) (.var 0)) EchoApply.minimum :=
      ((GenericFamily.relaySite r rfl Fin.elim0 locals ctx EchoApply.minimum).models Sig _).mpr (comp_refl _)
    exact .pair head call (comp_refl _)
  exact .handler (operated := operationResult) (signature := EchoApply.sig) rfl rfl actT ret body
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

theorem actual_mutation_inherits_and_is_typed :
    Typed mutation () mutationResult ∧ run mutation = GroundSchema.run mutation :=
  ⟨mutation_typed (),mutation_keeps_previous⟩

end Yulang.I144.C693.GroundSchema.Plus.Controls
