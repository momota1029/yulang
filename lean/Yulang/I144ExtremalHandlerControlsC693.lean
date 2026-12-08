import Yulang.I144GroundPlusControlsC693

namespace Yulang.I144.C693.GroundSchema.Plus.ExtremalControls
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open C690.HandlerComposition (returns operation)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)

def declaration (resultSlot : Fin 2) : Declaration Empty :=
  ⟨2,51,[52],.var (.inr 0),.var (.inr resultSlot)⟩

def sourceValue : Declaration Empty := ⟨1,71,[],.base .unit,.var (.inr 0)⟩

def arm : Resolved 2 := .letE (.request 1 (.lit .unit)) (.pair (.var 1) (.app (.var 2) (.var 0)))
def input (resultSlot : Fin 2) : Input 2 :=
  ⟨[declaration resultSlot,sourceValue],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) arm⟩
def program (resultSlot : Fin 2) : Program 2 1 := .ground (input resultSlot)

def algebra := CommonSignedRows.commonAlgebra 2
def queued : Common.Row := Common.rowJoin Common.rowEmpty
  (Common.rowJoin (algebra.head 51) (RowInference.keysRow algebra [52]))
def action : Computation := (.base .bool,queued)
def fetched : Common.Row := Common.rowJoin Common.rowEmpty
  (Common.rowJoin (algebra.head 71) (RowInference.keysRow algebra []))
def armRow : Common.Row := Common.rowJoin fetched queued
def returned : Computation := pure action.1
def result : Computation :=
  (.top,Common.rowJoin (CommonSignedRows.commonResidual [51] queued) (Common.rowJoin returned.2 armRow))

theorem well_typed (resultSlot : Fin 2) (v : Valuation (program resultSlot)) :
    Typed (program resultSlot) v result := by
  let sig := CommonEffectDeclarationInterpretation.interpret Empty.elim (declaration resultSlot)
  let pick := CommonEffectDeclarationInterpretation.interpret Empty.elim sourceValue
  let S := [sig,pick]
  have actionT : Typing (scopes := 2) S [] (.request 0 (.lit .bool)) action := by
    exact .request (signature := sig) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) (Common.rowLe_refl _)
  have returnT : Typing (scopes := 2) S (returns [] action) (.var 0) returned :=
    .var rfl (.mono (comp_refl _))
  let opResult := fun locals : Fin sig.locals → Common.Ty =>
    (Common.model.pair (sig.input locals) action.1,armRow)
  have opT (locals : Fin sig.locals → Common.Ty) :
      Typing (scopes := 2) S (operation [] sig locals action) arm.embed (opResult locals) := by
    let E := operation (s := 2) [] sig locals action
    let domain := pure (sig.output locals)
    let A := (sig.output locals,fetched)
    let E' : List (Binding 2) := .mono domain :: E
    have sampleT : Typing S E (.request 1 (.lit .unit)) A :=
      .request (signature := pick) (locals := fun _ => sig.output locals) (payloadRow := Common.rowEmpty)
        rfl (.lit (comp_refl _)) (Common.subtype_refl _) (Common.rowLe_refl _)
    have payload : Typing S E' (.var 1) (pure (sig.input locals)) :=
      .var rfl (.mono (comp_refl _))
    have resumeT : Typing S E' (.var 2) (pure (Comp.arrow Common.model domain action)) :=
      .var rfl (.mono (comp_refl _))
    have given : Typing S E' (.var 0) domain := .var rfl (.mono (comp_refl _))
    have resumed : Typing S E' (.app (.var 2) (.var 0)) action :=
      .app resumeT given ⟨Common.subtype_refl _,fun _ ev => ev.elim False.elim id⟩
    have pairT : Typing S E' (.pair (.var 1) (.app (.var 2) (.var 0)))
        (Common.model.pair (sig.input locals) action.1,queued) :=
      .pair payload resumed ⟨Common.subtype_refl _,fun _ ev => ev.elim False.elim id⟩
    exact .letComputed sampleT pairT (comp_refl _)
  exact .handler (operated := opResult) (signature := sig) rfl rfl actionT returnT opT
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

abbrev row := GroundSchema.declaration (declaration 1)

theorem both_binders_used : GenericFamily.observes 0 arm = true ∧ GenericFamily.observes 1 arm = true := ⟨rfl,rfl⟩

theorem chosen_extremes :
    GenericFamily.sample row arm ⟨0,by decide⟩ = .top ∧ GenericFamily.sample row arm ⟨1,by decide⟩ = .bottom := ⟨rfl,rfl⟩

theorem fallback_would_not_cover_stability :
    MaskedScope.uses (GenericFamily.stableUse row) arm = false := rfl
theorem directional_covers : MaskedScope.uses (GenericFamily.dominanceUse row arm) arm = true := rfl

theorem actual_new_plan : ∃ p, run (program 1) = .guarded (input 1) p := by
  have no : (GroundSchema.run (program 1)).rejects = false := by
    apply Bool.eq_false_iff.mpr
    exact fun bad => GroundSchema.rejects_safe _ _ bad () result (well_typed 1 ())
  exact actual_added_plan (input 1) (by decide) rfl rfl no

theorem actual_principal :
    ∃ a ∈ (run (program 1)).plans, ∀ v out, Typed (program 1) v out ↔ a.Up v out :=
  Plus.actual_principal (input 1) (by decide) rfl ⟨(),result,well_typed 1 ()⟩

theorem shared_variable_retains_prior :
    run (program 0) = GroundSchema.run (program 0) :=
  inherited_unsupported (input 0) rfl

theorem excluded_case_remains_typable : Typed (program 0) () result := well_typed 0 ()

end Yulang.I144.C693.GroundSchema.Plus.ExtremalControls
