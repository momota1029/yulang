import Yulang.I144PositiveRequestC694

namespace Yulang.I144.C694
open C693.GenericFamily
open C690.HandlerComposition (operation)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)

structure ReifiedArm (table : List (Decl 0)) (r : Decl 0) (arm : Resolved s) where
  values : Fin r.locals → Closed
  certificate : ArmCertificate table r arm
  exactValues : (fun j => eval (values j)) = certificate.assignment

theorem ReifiedArm.lift {arm : Resolved s} (rep : ReifiedArm table r arm) (Γ : List (Binding s)) (input : Computation)
    (l : Fin r.locals → Common.Ty) (out : Computation) :
    Typing (semantics table Fin.elim0)
      (operation Γ (r.interpret Fin.elim0) (fun j => eval (rep.values j)) input) arm.embed out →
    Typing (semantics table Fin.elim0) (operation Γ (r.interpret Fin.elim0) l input) arm.embed out := by
  intro typed
  let opCtx := fun choice : Fin r.locals → Common.Ty =>
    operation Γ (r.interpret Fin.elim0) choice input
  have h := congrArg opCtx rep.exactValues
  have moved : Typing (semantics table Fin.elim0) (opCtx rep.certificate.assignment) arm.embed out := h ▸ typed
  exact rep.certificate.transfer Fin.elim0 Γ input l out moved

def reifiedExtremal (r : Decl 0) (arm : Resolved s) :
    Fin r.locals → Closed := fun j => if flagsOf r arm j then .top else .bottom

theorem reified_extremal_exact (r : Decl 0) (arm : Resolved s) :
    (fun j => eval (reifiedExtremal r arm j)) = sample r arm := by
  funext j
  unfold reifiedExtremal sample extreme
  split <;> rfl

def reifyArm (r : Decl 0) (arm : Resolved s) : Option (ReifiedArm table r arm) :=
  if stable : C693.MaskedScope.uses (stableUse r) arm = true then
    some ⟨fun _ => .bottom,stableCertificate r arm stable,rfl⟩
  else if dominant : C693.MaskedScope.uses (dominanceUse r arm) arm = true then
    some ⟨reifiedExtremal r arm,extremalCertificate r arm dominant,reified_extremal_exact r arm⟩
  else if linked : C693.RelayScope.allows (C693.RelayScope.mask 0) 0 arm = true then
    if width : structurallyIncluded r.arg r.result = true then
      some ⟨fun _ => .bottom,subtypeRelayCertificate r arm width linked,rfl⟩
    else none
  else none

end Yulang.I144.C694
