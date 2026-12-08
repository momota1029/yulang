import Yulang.I144ExtremalHandlerControlsC693

namespace Yulang.I144.C693.GroundSchema.Plus.RelayControls
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open C690.HandlerComposition (operation returns joinArms)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (pure comp_refl)

def anchored : Resolved 1 := .app (.var 2) (.var 1)
def arm : Resolved 1 := .letE (.lit .unit) (.pair anchored (.variant 29 anchored))
def input : Input 1 := ⟨[EchoApply.declaration],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) arm⟩
def program : Program 1 1 := .ground input
def ret : Computation := pure EchoApply.minimum.1
def witnessedArm : Computation := C690.FamilySemantics.productComp EchoApply.minimum
  (Common.model.variant 29 EchoApply.minimum.1,EchoApply.minimum.2)
def result : Computation := joinArms EchoApply.sig EchoApply.minimum ret witnessedArm

abbrev row := declaration EchoApply.declaration

theorem stable_fails : MaskedScope.uses (GenericFamily.stableUse row) arm = false := rfl
theorem lone_extremum_fails : MaskedScope.uses (GenericFamily.dominanceUse row arm) arm = false := rfl
theorem relay_proves_linked_uses :
    GenericFamily.tied row.arg row.result = true ∧ RelayScope.allows (RelayScope.mask 0) 0 arm = true :=
  ⟨rfl,rfl⟩

theorem typed (v : Valuation program) : Typed program v result := by
  let S := [EchoApply.sig]
  have retT : Typing (scopes := 1) S (returns [] EchoApply.minimum) (.var 0) ret :=
    .var rfl (.mono (comp_refl _))
  have armT (locals : Fin EchoApply.sig.locals → Common.Ty) :
      Typing (scopes := 1) S (operation [] EchoApply.sig locals EchoApply.minimum) arm.embed witnessedArm := by
    let Γ := operation (s := 1) [] EchoApply.sig locals EchoApply.minimum
    let binding : Binding 1 := .poly (.lit .unit) Γ
    have x : Typing S (binding :: Γ) anchored.embed EchoApply.minimum :=
      (((GenericFamily.relaySite row rfl Fin.elim0 locals [] EchoApply.minimum).push binding).models S _).mpr (comp_refl _)
    have y := Typing.variant (l := 29) x (comp_refl (Common.model.variant 29 EchoApply.minimum.1,EchoApply.minimum.2))
    exact .letValue rfl (.lit (comp_refl (pure (.base .unit)))) (.pair x y (comp_refl witnessedArm))
  exact .handler (operated := fun _ => witnessedArm) (signature := EchoApply.sig) rfl rfl
    EchoApply.requested retT armT (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)

theorem actual_relay_plan : ∃ p, run program = .guarded input p := by
  have good : (GroundSchema.run program).rejects = false := by
    apply Bool.eq_false_iff.mpr
    exact fun no => GroundSchema.rejects_safe _ _ no () result (typed ())
  exact actual_added_plan input (by decide) rfl rfl good

theorem actual_relay_principal :
    ∃ a ∈ (run program).plans, ∀ v out, Typed program v out ↔ a.Up v out :=
  Plus.actual_principal input (by decide) rfl ⟨(),result,typed ()⟩

end Yulang.I144.C693.GroundSchema.Plus.RelayControls
