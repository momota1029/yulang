import Yulang.I144GroundSchemaFrontC693

namespace Yulang.I144.C693.GroundSchema.Controls
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open CommonEffectRecursiveSource (Binding Typing)
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input External)
open Yulang.I143.C679.LetEta (pure comp_refl)

def d : Declaration Empty := ⟨0,41,[42],.base .bool,.base .int⟩
def x : External := ⟨.base .bool,[43]⟩
def authored : Input 3 := ⟨[d],[x],.letE (.request 0 (.var 0)) (.pair (.var 0) (.lit .unit))⟩
def program : Program 3 1 := .ground authored

theorem inside : F program := by decide

theorem locals_zero : ∀ row ∈ authored.declarations, row.locals = 0 := by
  intro row member
  change row ∈ [d] at member
  have eq : row = d := List.mem_singleton.mp member
  subst row
  rfl

def algebra := CommonSignedRows.commonAlgebra 3
def emitted : Common.Row := Common.rowJoin (x.eval 3).2
  (Common.rowJoin (algebra.head 41) (RowInference.keysRow algebra [42]))
def requested : Computation := (.base .int,emitted)
def result : Computation := (Common.model.pair (.base .int) (.base .unit),emitted)

theorem typed (v : Valuation program) : Typed program v result := by
  let sig := CommonEffectDeclarationInterpretation.interpret Empty.elim d
  let Γ : List (Binding 3) := [.mono (x.eval 3)]
  have arg : Typing [sig] Γ (.var 0) (x.eval 3) :=
    .var rfl (.mono (comp_refl _))
  have req : Typing [sig] Γ (.request 0 (.var 0)) requested :=
    .request (signature := sig) (locals := Fin.elim0) rfl arg
      (Common.subtype_refl _) (Common.rowLe_refl _)
  have stored : Typing [sig] (.mono (pure (.base .int)) :: Γ) (.var 0) (pure (.base .int)) :=
    .var rfl (.mono (comp_refl _))
  have ret : Typing [sig] (.mono (pure (.base .int)) :: Γ)
      (.pair (.var 0) (.lit .unit)) (pure (Common.model.pair (.base .int) (.base .unit))) :=
    .pair stored (.lit (comp_refl _))
      ⟨Common.subtype_refl _,fun _ ev => ev.elim False.elim False.elim⟩
  exact .letComputed req ret ⟨Common.subtype_refl _,fun _ ev => ev.elim id False.elim⟩

theorem supported : safeHandlers authored = true := rfl

theorem actual_principal :
    ∃ a ∈ (run program).plans, ∀ v out, Typed program v out ↔ a.Up v out :=
  actual_ground_principal authored inside supported ⟨(),result,typed ()⟩

theorem actual_schema_used :
    ∃ p, run program = .guarded authored p := by
  have good : (GenericFamily.run program).rejects = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact GenericFamily.actual_rejected_safe program h () result (typed ())
  exact actual_ground_plan authored inside supported good

open Yulang.I143.C687

def localRequests : Input 1 := ⟨[EchoApply.declaration],[],
  .pair (.request 0 (.lit .int)) (.request 0 (.lit .bool))⟩

def localProgram : Program 1 1 := .ground localRequests
def localValue (b : Inference.Base) : Computation := (.base b,EchoApply.effect)
def localPair : Computation := C690.FamilySemantics.productComp (localValue .int) (localValue .bool)

theorem local_request_typed (b : Inference.Base) :
    Typing (scopes := 1) [EchoApply.sig] [] (.request 0 (.lit b)) (localValue b) := by
  refine .request (signature := EchoApply.sig) (locals := fun _ => .base b) (payloadRow := Common.rowEmpty)
    rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  intro p h
  exact h.elim False.elim (fun y => y.elim id False.elim)

theorem local_pair_typed (v : Valuation localProgram) : Typed localProgram v localPair :=
  .pair (local_request_typed .int) (local_request_typed .bool) (comp_refl _)

theorem local_requests_actual_principal :
    ∃ a ∈ (run localProgram).plans, ∀ v out, Typed localProgram v out ↔ a.Up v out :=
  actual_ground_principal localRequests (by decide) rfl ⟨(),localPair,local_pair_typed ()⟩

theorem local_requests_generated : ∃ p, run localProgram = .guarded localRequests p := by
  have good : (GenericFamily.run localProgram).rejects = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact GenericFamily.actual_rejected_safe localProgram h () localPair (local_pair_typed ())
  exact actual_ground_plan localRequests (by decide) rfl good

theorem polymorphic_handler_not_reclassified :
    run GenericFamily.Controls.groundEcho = .old (GenericFamily.run GenericFamily.Controls.groundEcho) :=
  retains_private_handler _ rfl

end Yulang.I144.C693.GroundSchema.Controls
