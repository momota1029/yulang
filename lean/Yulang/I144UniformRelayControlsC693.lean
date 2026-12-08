import Yulang.I144SelectedFamilyC693

namespace Yulang.I144.C693.GroundSchema.Plus.UniformRelayControls
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open C690.HandlerComposition (operation returns joinArms)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (TyTerm Comp)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure comp_refl)

def nominal : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
def d : Declaration Empty :=
  ⟨1,91,[],.record 7 nominal (.record 9 (.base .unit) .exactEmpty),.record 7 nominal .emptyRecord⟩

def payload : Resolved 1 := .record 7 (.lit .bool) (.record 9 (.lit .unit) .emptyRecord)
def arm : Resolved 1 := .app (.var 1) (.var 0)
def input : Input 1 := ⟨[d],[],.handler .all 0 (.request 0 payload) (.var 0) arm⟩
def program : Program 1 1 := .ground input
def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim d

abbrev row := GroundSchema.declaration d

def payloadValue : Common.Ty := Common.model.record 7 (.base .bool)
  (Common.model.record 9 (.base .unit) Common.model.exactEmpty)
def payloadOut := pure payloadValue
def resultValue : Common.Ty := Common.model.record 7 (.base .bool) Common.model.emptyRecord
def emitted := Common.rowJoin Common.rowEmpty
  (Common.rowJoin ((CommonSignedRows.commonAlgebra 1).head 91)
    (RowInference.keysRow (CommonSignedRows.commonAlgebra 1) []))
def action : Computation := (resultValue,emitted)
def ret : Computation := pure resultValue
def result : Computation := joinArms sig action ret action

theorem annotations_not_equal : GenericFamily.tied row.arg row.result = false := rfl
theorem independent_width : GenericFamily.structurallyIncluded row.arg row.result = true := by
  change (GenericFamily.checkUniform (.record 7 nominal (.record 9 (.base .unit) .exactEmpty))
    (.record 7 nominal .emptyRecord)).isSome = true
  simp [GenericFamily.checkUniform,nominal]
theorem previous_certificates_unavailable :
    (GenericFamily.discover (table := schema input.declarations) row arm).isSome = false := rfl

theorem typed (v : Valuation program) : Typed program v result := by
  let S := [sig]
  have nilT : Typing (scopes := 1) S [] .emptyRecord (pure Common.model.exactEmpty) :=
    .emptyRecord (comp_refl _)
  have small : Typing (scopes := 1) S [] (.record 9 (.lit .unit) .emptyRecord)
      (pure (Common.model.record 9 (.base .unit) Common.model.exactEmpty)) :=
    .record (.lit (comp_refl (pure (.base .unit)))) nilT Common.exactEmpty_below_width
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  have pt : Typing (scopes := 1) S [] payload.embed payloadOut :=
    .record (.lit (comp_refl (pure (.base .bool)))) small (GenericFamily.record_width _ _ _)
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  have actT : Typing (scopes := 1) S [] (.request 0 payload.embed) action :=
    .request (signature := sig) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl pt (Common.subtype_refl _) (Common.rowLe_refl _)
  have retT : Typing (scopes := 1) S (returns [] action) (.var 0) ret :=
    .var rfl (.mono (comp_refl _))
  have armT (locals : Fin sig.locals → Common.Ty) :
      Typing (scopes := 1) S (operation [] sig locals action) arm.embed action :=
    ((GenericFamily.subtypeRelaySite row independent_width Fin.elim0 locals [] action).models S _).mpr (comp_refl _)
  exact .handler (operated := fun _ => action) (signature := sig) rfl rfl actT retT armT
    (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)

theorem supported_width : supported input = true := by
  have clean : RelayScope.allows (RelayScope.mask 0) 0 arm = true := rfl
  have h : GenericFamily.discover (table := schema input.declarations) row arm = none := rfl
  have choice : (GenericFamily.discoverPlus (table := schema input.declarations) row arm).isSome = true := by
    simp [GenericFamily.discoverPlus,h,independent_width,clean]
  change ((((false || (GenericFamily.discoverPlus (table := schema input.declarations) row arm).isSome) &&
    true) && true) && true) = true
  rw [choice]
  rfl
theorem actual_plan :
    ∃ p, run program = .guarded input p := by
  have good : (GroundSchema.run program).rejects = false := by
    apply Bool.eq_false_iff.mpr
    exact fun no => GroundSchema.rejects_safe _ _ no () result (typed ())
  exact actual_added_plan input (by decide) rfl supported_width good

theorem actual_principal :
    ∃ a ∈ (run program).plans, ∀ v out, Typed program v out ↔ a.Up v out :=
  Plus.actual_principal input (by decide) supported_width ⟨(),result,typed ()⟩

end Yulang.I144.C693.GroundSchema.Plus.UniformRelayControls
