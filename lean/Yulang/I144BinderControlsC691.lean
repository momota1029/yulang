import Yulang.I144BoundLambdaC691

namespace Yulang.I144.C691.BinderControls
open C690.Fragment (Program F)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.ValuationObstruction (positive negative)

abbrev tbl := C690.Controls.send.table
abbrev sendAST := C690.Controls.send.ast

def lets (isComputed : Bool) : Resolved 1 :=
  if isComputed then
    .letE (.app sendAST (.var 0)) (.pair (.var 1) (.var 0))
  else
    .letE (.var 0) (.pair (.var 0) (.app sendAST (.var 0)))

def input (computed : Bool) : SymbolicEntry.Input 1 := ⟨tbl,.lam (lets computed)⟩
def program (computed : Bool) : Program 1 1 := .family (input computed)

def packed (computed : Bool) : OpenBody.Packet tbl 1 (lets computed) :=
  (OpenBody.compile tbl 1 (lets computed)).get (by cases computed <;> rfl)

theorem actual_binder_plan (b : Bool) :
    BoundLambda.candidate (program b) = .plan (input b) (.bound _ (packed b)) := by cases b <;> rfl

theorem actual_binder_principal (b : Bool) :
    ∃ p ∈ (BoundLambda.candidate (program b)).results, ∀ v out, Typed (program b) v out ↔ p.Up v out := by
  rw [actual_binder_plan]
  exact ⟨_,List.mem_singleton_self _,BoundLambda.exact_scheme _ _⟩

def boolean : Computation := pure (.base .bool)
def integer : Computation := pure (.base .int)
def noisy : Computation := (.base .bool,Yulang.I143.C680.FreeAxisFamily.row 99)

theorem bound_boolean_allowed (computed : Bool) :
    (packed computed).code.Holds positive (BoundLambda.env boolean) := by
  cases computed
  · exact ⟨trivial,trivial,trivial,comp_refl _⟩
  · exact ⟨⟨trivial,comp_refl _⟩,trivial,trivial⟩

theorem bound_int_allowed_at_int (computed : Bool) :
    (packed computed).code.Holds negative (BoundLambda.env integer) := by
  cases computed
  · exact ⟨trivial,trivial,trivial,comp_refl _⟩
  · exact ⟨⟨trivial,comp_refl _⟩,trivial,trivial⟩

theorem same_captured_boolean_not_allowed_at_int (computed : Bool) :
    ¬ (packed computed).code.Holds negative (BoundLambda.env boolean) := by
  have different : ¬ Common.Subtype (.base .bool) (.base .int) :=
    fun h => (by decide : Inference.Base.bool ≠ .int) ((BaseOrder.base_iff _ _).mp h)
  cases computed
  · exact fun h => different h.2.2.2.1
  · exact fun h => different h.1.2.1

theorem effectful_capture_denied_when_passed_directly :
    ¬ (packed true).code.Holds positive (BoundLambda.env noisy) := by
  intro hold
  have seen : noisy.2 (99,[0]) :=
    ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩
  exact hold.1.2.2 _ seen

theorem source_binder_has_results (b : Bool) :
    ∃ out, Typed (program b) positive out := by
  let a := BoundLambda.Plan.scheme (s := 1) (input b) (.bound _ (packed b))
  let witness : a.Params positive := ⟨boolean,bound_boolean_allowed b⟩
  exact ⟨a.instantiate positive witness,a.sound positive witness⟩

def lambdaConstant : SymbolicEntry.Input 1 := ⟨tbl,.lam C690.ValuationObstruction.applied⟩
def constantProg : Program 1 1 := .family lambdaConstant
def closedPlan : ClosedLambda.Plan lambdaConstant.table lambdaConstant.ast :=
  (ClosedLambda.compile lambdaConstant.table lambdaConstant.ast).get (by rfl)

theorem closed_effectful_actual :
    ClosedLambda.candidate constantProg = .lambda lambdaConstant closedPlan := rfl

theorem closed_effectful_principal :
    ∃ p ∈ (ClosedLambda.candidate constantProg).results, ∀ v out, Typed constantProg v out ↔ p.Up v out := by
  rw [closed_effectful_actual]
  exact ⟨_,List.mem_singleton_self _,ClosedLambda.exact_scheme _ _⟩

end Yulang.I144.C691.BinderControls
