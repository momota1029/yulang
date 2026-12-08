import Yulang.I144RelayTransportC693
import Yulang.I144StablePrivateHandlerC693

namespace Yulang.I144.C693.GenericFamily
open C690.HandlerComposition (operation)
open CommonEffectRecursiveSource (Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

def tied : Centre n m → Centre n m → Bool
  | .parameter i,.parameter j => decide (i = j)
  | .authored t,.authored u => decide (t = u)
  | _,_ => false

theorem tied_eq (a b : Centre n m) (h : tied a b = true) (v : Fin n → Common.Ty) (l : Fin m → Common.Ty) :
    a.eval v l = b.eval v l := by
  cases a <;> cases b <;> simp only [tied,Bool.false_eq_true] at h
  all_goals try contradiction
  · rename_i i j
    obtain rfl : i = j := of_decide_eq_true h
    rfl
  · rename_i t u
    obtain rfl : t = u := of_decide_eq_true h
    rfl

def relaySite (r : Decl n) (h : tied r.arg r.result = true) (v : Fin n → Common.Ty)
    (l : Fin r.locals → Common.Ty) (Γ : List (Binding s)) (input : Computation) :
    RelayScope.Site (operation Γ (r.interpret v) l input) 0 input :=
  { payload := r.arg.eval v l
    domain := r.result.eval v l
    admits := by rw [tied_eq r.arg r.result h v l]; exact Common.subtype_refl _
    valueSlot := rfl
    callSlot := rfl }

def relayCertificate {table : List (Decl n)} (r : Decl n) (arm : Resolved s)
    (same : tied r.arg r.result = true) (keep : RelayScope.allows (RelayScope.mask 0) 0 arm = true) :
    ArmCertificate table r arm :=
  ⟨defaultLocals r,fun v Γ input locals out h =>
    let left := relaySite r same v (defaultLocals r) Γ input
    let right := relaySite r same v locals Γ input
    (RelayScope.transport _ arm _ _ (RelayScope.mask 0) 0 input left right keep
      (RelayScope.shared_outer _ Γ _ _ _ _) out).mp h⟩

def discover {table : List (Decl n)} (r : Decl n) (arm : Resolved s) : Option (ArmCertificate table r arm) :=
  if stable : MaskedScope.uses (stableUse r) arm = true then some (stableCertificate r arm stable)
  else if extreme : MaskedScope.uses (dominanceUse r arm) arm = true then some (extremalCertificate r arm extreme)
  else if same : tied r.arg r.result = true then
    if keep : RelayScope.allows (RelayScope.mask 0) 0 arm = true then some (relayCertificate r arm same keep)
    else none
  else none

end Yulang.I144.C693.GenericFamily
