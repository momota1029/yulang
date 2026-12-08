import Yulang.I144RelayRefinementC694

namespace Yulang.I144.C694.Mixed
open C693.GenericFamily
open C690.HandlerComposition (operation)
open CommonEffectRecursiveSource (Binding BindingTyping BindingLookup Typing)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

def mask : Nat → Bool := fun j => decide (j ≠ 1)

def argFlags (r : Decl n) (j : Fin r.locals) : Bool := r.arg.wantsHigh j true

def maximumArg (r : Decl n) : Fin r.locals → Common.Ty := extreme (argFlags r)

theorem payload_refines (r : Decl n) (cov : r.arg.tests (argFlags r) true = true)
    (v : Fin n → Common.Ty) (l : Fin r.locals → Common.Ty) :
    Common.Subtype (r.arg.eval v l) (r.arg.eval v (maximumArg r)) :=
  centre_extremal r.arg (argFlags r) true cov v l

theorem ordinary_slots (table : List (Decl n)) (r : Decl n)
    (cov : r.arg.tests (argFlags r) true = true)
    (v : Fin n → Common.Ty) (l : Fin r.locals → Common.Ty)
    (Γ : List (Binding s)) (act : Computation) :
    RelayRefinement.Observe (semantics table v) mask
      (operation Γ (r.interpret v) (maximumArg r) act) (operation Γ (r.interpret v) l act) := by
  intro j on out h
  cases j with
  | zero =>
    simp only [operation,BindingLookup,List.getElem?_cons_zero,Option.some.injEq,exists_eq_left'] at h ⊢
    have old := (BindingTyping.mono_iff _ _ _).mp h
    refine .mono ⟨Common.subtype_trans (payload_refines r cov v l) old.1,old.2⟩
  | succ j =>
    cases j with
    | zero => contradiction
    | succ j => exact h

def certificate {table : List (Decl n)} (r : Decl n) (arm : Resolved s)
    (cov : r.arg.tests (argFlags r) true = true)
    (inc : structurallyIncluded r.arg r.result = true)
    (tied : C693.RelayScope.allows mask 0 arm = true) :
    ArmCertificate table r arm :=
  ⟨maximumArg r,fun v Γ act locals out h =>
    let first := subtypeRelaySite r inc v (maximumArg r) Γ act
    let next := subtypeRelaySite r inc v locals Γ act
    RelayRefinement.transfer _ arm _ _ mask 0 act first next tied
      (ordinary_slots table r cov v locals Γ act) out h⟩

def discoverMixed {table : List (Decl n)} (r : Decl n) (arm : Resolved s) :
    Option (ArmCertificate table r arm) :=
  (discoverPlus (table := table) r arm).orElse fun _ =>
    if keep : C693.RelayScope.allows mask 0 arm = true then
      if dir : r.arg.tests (argFlags r) true = true then
        if inc : structurallyIncluded r.arg r.result = true then some (certificate r arm dir inc keep)
        else none
      else none
    else none

def reifiedMaximum (r : Decl 0) : Fin r.locals → Closed :=
  fun j => if argFlags r j then .top else .bottom

theorem reified_maximum_exact (r : Decl 0) :
    (fun j => eval (reifiedMaximum r j)) = maximumArg r := by
  funext j
  unfold reifiedMaximum maximumArg extreme
  split <;> rfl

def reifyMixed {table : List (Decl 0)} (r : Decl 0) (arm : Resolved s) :
    Option (ReifiedArm table r arm) :=
  (reifyArm r arm).orElse fun _ =>
    if keep : C693.RelayScope.allows mask 0 arm = true then
      if dir : r.arg.tests (argFlags r) true = true then
        if inc : structurallyIncluded r.arg r.result = true then
          some ⟨reifiedMaximum r,certificate r arm dir inc keep,reified_maximum_exact r⟩
        else none
      else none
    else none

end Yulang.I144.C694.Mixed
