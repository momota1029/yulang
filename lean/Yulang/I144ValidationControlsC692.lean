import Yulang.I144OuterValidationC692

namespace Yulang.I144.C692.ValidationControls
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open BaseUnionCode (Mask mask)
open Finite (Sample Readback pureSample effectSample)
open PolyControls (former formerInput inputAt programAt captureInput captureProgram tbl sendAST)
open Yulang.I143.C679.LetEta (pure comp_refl)

def atBool : Fin 1 → Mask := fun _ => mask [.bool]
def atInt : Fin 1 → Mask := fun _ => mask [.int]
def boolSample : Sample := pureSample (mask [.bool])
def intSample : Sample := pureSample (mask [.int])
def opaqueSample : Sample := ⟨boolSample.computation,none⟩

theorem root_int_checked :
    (Finite.validate (inputAt .int) atInt none (Outer.run (programAt .int))).label = "checked" := rfl
theorem root_int_empty_here :
    (Finite.validate (inputAt .int) atBool none (Outer.run (programAt .int))).label = "empty here" := rfl
theorem requested_argument :
    (Finite.validate formerInput atBool none (Outer.run former)).label = "argument needed" := rfl

def good := Finite.validate formerInput atBool (some boolSample) (Outer.run former)
def unsuitable := Finite.validate formerInput atBool (some intSample) (Outer.run former)
def unavailable := Finite.validate formerInput atBool (some opaqueSample) (Outer.run former)

theorem bound_argument_checked : good.label = "checked" := rfl
theorem wrong_argument_only_unsuitable : unsuitable.label = "argument unsuitable" := rfl
theorem unknown_row_keeps_model : unavailable.label = "model pending" := rfl

theorem same_fiber_has_type :
    ∃ out, Typed former (valuation atBool) out :=
  ⟨_,Finite.confirmed_source formerInput atBool good _ rfl⟩

theorem retained_effectful_capture :
    (Finite.validate captureInput atBool (some (effectSample (mask [.int]) 99)) (Outer.run captureProgram)).label =
      "checked" := rfl

def unused (b : Inference.Base) : SymbolicEntry.Input 1 :=
  ⟨tbl,.letE (.lam (.app sendAST (.lit b))) (.lit .unit)⟩
def unusedProg (b : Inference.Base) : Program 1 1 := .family (unused b)

theorem unused_good_rhs_checked :
    (Finite.validate (unused .bool) atBool none (Outer.run (unusedProg .bool))).label = "checked" := rfl

theorem unused_bad_rhs_is_not_skipped :
    (Finite.validate (unused .int) atBool none (Outer.run (unusedProg .int))).label = "empty here" := rfl

end Yulang.I144.C692.ValidationControls
