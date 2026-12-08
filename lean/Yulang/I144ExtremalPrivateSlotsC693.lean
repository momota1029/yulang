import Yulang.I144PrivateVarianceC693

namespace Yulang.I144.C693.GenericFamily
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding SemanticSignature)
open Core.PresenceGeneration (TyTerm Comp)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

/-! Choose the extremal assignment from the used lexical slots, then
check its directional obligations structurally. Occurrence counting
is not a correctness assumption; the checked direction is. -/
def wantsHigh (matchVar : α → Bool) (positive : Bool) : TyTerm α → Bool
  | .var x => positive && matchVar x
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    wantsHigh matchVar positive a || wantsHigh matchVar positive b
  | .variant _ a | .required _ a => wantsHigh matchVar positive a
  | .arrow a _ b _ => wantsHigh matchVar (!positive) a || wantsHigh matchVar positive b
  | _ => false

def Centre.wantsHigh (p : Centre n m) (j : Fin m) (s : Bool) : Bool :=
  match p with
  | .authored t => GenericFamily.wantsHigh (Sum.elim Empty.elim (fun x => decide (x = j))) s t
  | _ => false

def observes (slot : Nat) (e : Resolved s) : Bool :=
  ! MaskedScope.uses (fun j => decide (j ≠ slot)) e

def flagsOf (r : Decl n) (arm : Resolved s) (j : Fin r.locals) : Bool :=
  (observes 0 arm && r.arg.wantsHigh j true) ||
    (observes 1 arm && r.result.wantsHigh j false)

def dominanceUse (r : Decl n) (arm : Resolved s) : Nat → Bool
  | 0 => r.arg.tests (flagsOf r arm) true
  | 1 => r.result.tests (flagsOf r arm) false
  | _ => true

def sample (r : Decl n) (arm : Resolved s) : Fin r.locals → Common.Ty := extreme (flagsOf r arm)

def chosenArg (r : Decl n) (v : Fin n → Common.Ty) (_arm : Resolved s) (locals : Fin r.locals → Common.Ty) :
    Computation := pure (r.arg.eval v locals)

def chosenCont (r : Decl n) (v : Fin n → Common.Ty) (_arm : Resolved s) (input : Computation)
    (locals : Fin r.locals → Common.Ty) : Computation :=
  pure (Comp.arrow Common.model (pure (r.result.eval v locals)) input)

def selectArg (r : Decl n) (v : Fin n → Common.Ty) (arm : Resolved s)
    (locals : Fin r.locals → Common.Ty) : Computation :=
  if dominanceUse r arm 0 then chosenArg r v arm locals else chosenArg r v arm (sample r arm)

def selectCont (r : Decl n) (v : Fin n → Common.Ty) (arm : Resolved s) (input : Computation)
    (locals : Fin r.locals → Common.Ty) : Computation :=
  if dominanceUse r arm 1 then chosenCont r v arm input locals else chosenCont r v arm input (sample r arm)

def hybrid (Γ : List (Binding s)) (r : Decl n) (v : Fin n → Common.Ty) (arm : Resolved s)
    (input : Computation) (locals : Fin r.locals → Common.Ty) : List (Binding s) :=
  .mono (selectArg r v arm locals) :: .mono (selectCont r v arm input locals) :: Γ

theorem select_arg_below (r : Decl n) (v : Fin n → Common.Ty) (_arm : Resolved s) (locals : Fin r.locals → Common.Ty) :
    Comp.le Common.model (selectArg r v arm locals) (chosenArg r v arm (sample r arm)) := by
  by_cases h : r.arg.tests (flagsOf r arm) true = true
  · have le := centre_extremal r.arg (flagsOf r arm) true h v locals
    exact ⟨by simp only [selectArg,dominanceUse,h,ite_true,chosenArg]; exact le,
      by simp only [selectArg,dominanceUse,h,ite_true,chosenArg]; exact Common.rowLe_refl _⟩
  · have eq : r.arg.tests (flagsOf r arm) true = false := Bool.eq_false_iff.mpr h
    rw [show selectArg r v arm locals = chosenArg r v arm (sample r arm) by simp [selectArg,dominanceUse,eq]]
    exact ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

theorem select_cont_below (r : Decl n) (v : Fin n → Common.Ty) (arm : Resolved s) (input : Computation)
    (locals : Fin r.locals → Common.Ty) :
    Comp.le Common.model (selectCont r v arm input locals) (chosenCont r v arm input (sample r arm)) := by
  by_cases h : r.result.tests (flagsOf r arm) false = true
  · have le := centre_extremal r.result (flagsOf r arm) false h v locals
    refine ⟨?_,?_⟩
    · simp only [selectCont,dominanceUse,h,ite_true,chosenCont]
      exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨le,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩
    · simp only [selectCont,dominanceUse,h,ite_true,chosenCont]
      exact Common.rowLe_refl _
  · have eq : r.result.tests (flagsOf r arm) false = false := Bool.eq_false_iff.mpr h
    rw [show selectCont r v arm input locals = chosenCont r v arm input (sample r arm) by simp [selectCont,dominanceUse,eq]]
    exact ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

theorem hybrid_refines (S : List SemanticSignature) (Γ : List (Binding s)) (r : Decl n)
    (v : Fin n → Common.Ty) (arm : Resolved s) (input : Computation) (locals : Fin r.locals → Common.Ty) :
    C690.CaptureTransport.Env S
      (C690.HandlerComposition.operation Γ (r.interpret v) (sample r arm) input)
      (hybrid Γ r v arm input locals) :=
  .cons (.mono (select_arg_below r v arm locals))
    (.cons (.mono (select_cont_below r v arm input locals)) (C690.CaptureTransport.Env.same Γ))

theorem hybrid_agrees (S : List SemanticSignature) (Γ : List (Binding s)) (r : Decl n)
    (v : Fin n → Common.Ty) (arm : Resolved s) (input : Computation) (locals : Fin r.locals → Common.Ty) :
    MaskedScope.Agree S (dominanceUse r arm)
      (hybrid Γ r v arm input locals)
      (C690.HandlerComposition.operation Γ (r.interpret v) locals input) := by
  intro j on c
  cases j with
  | zero => simp [hybrid,selectArg,on,chosenArg,C690.HandlerComposition.operation,Decl.interpret,
      CommonEffectRecursiveSource.BindingLookup]
  | succ j =>
    cases j with
    | zero => simp [hybrid,selectCont,on,chosenCont,C690.HandlerComposition.operation,Decl.interpret,
        CommonEffectRecursiveSource.BindingLookup]
    | succ j => rfl

end Yulang.I144.C693.GenericFamily
