import Yulang.I146CompoundRootDataReadbackC701
import Yulang.I146FamilySendActualResidualC701

/-! A positive data argument is not a license to narrow a
contravariant higher-order argument. This second resolved source is
typable but the trial defers it without changing that source packet. -/
namespace Yulang.I146.C701.Covariant

open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Send (richerFamilySlices)
open Yulang.I146.C701.Walk
open Yulang.I146.C701.Fresh
open Yulang.I146.C699.Local.Higher
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)
open Common (rowEmpty)

def negativeCapture : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.lam (.app (.var 0) (.var 1))))⟩

def minRoot : Computation := (.bottom,rowEmpty)
def unitVal : Computation := pure (.base .unit)
def capturedFn : Computation := fnValue minRoot unitVal rowEmpty
def negativeArg : Computation := fnValue capturedFn (evalRows capturedFn.2 unitVal) rowEmpty
def witness : Computation := fnValue minRoot (evalRows minRoot.2 unitVal) rowEmpty

theorem negative_capture_has_a_declared_result : Declarative negativeCapture witness := by
  change Typing [] [] (.lam (.app (.var 0) (.lam (.app (.var 0) (.var 1))))) _
  apply Typing.lam (a := minRoot) (b := evalRows minRoot.2 unitVal) _ (comp_refl _)
  apply Typing.app (a := negativeArg) (b := unitVal) (ef := minRoot.2)
  · exact .var rfl (.mono ⟨bottom_subtype _,Common.rowLe_refl _⟩)
  · refine .lam (a := capturedFn) (b := evalRows capturedFn.2 unitVal) ?_ (comp_refl _)
    exact .app (a := minRoot) (b := unitVal) (ef := capturedFn.2)
      (.var rfl (.mono (comp_refl _))) (.var rfl (.mono (comp_refl _))) (comp_refl _)
  · exact comp_refl _

theorem negative_argument_stays_outside_the_trial :
    positiveReadback (n := 1) negativeCapture = none := rfl

theorem negative_argument_is_not_a_source_rejection :
    let p : Program 1 1 := .ground negativeCapture
    advance richerFamilySlices p (prepare p) = prepare p ∧ (original p).Holds () witness := by
  dsimp only
  let p : Program 1 1 := .ground negativeCapture
  have fit := (deferred_models (original p) () _).mpr negative_capture_has_a_declared_result
  exact ⟨(keeping_actual_unhandled_models richerFamilySlices p (prepare p) (original p) rfl rfl () _ fit).1,fit⟩

theorem positive_call_conserves : Conserving (positiveCall (n := n)) := by
  intro f x a b value old ran
  unfold positiveCall at ran
  split at ran
  · split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨Nat.le_succ _,rfl,⟨[_],rfl⟩,prefix_refl _,
        ⟨fun j m => Nat.lt_trans (old.1 j m) (Nat.lt_succ_self _),old.2⟩⟩
    · cases ran
  · exact add_call_extends _ _ _ _ _ old ran

theorem positive_call_scoped : ScopedCall (positiveCall (n := n)) := by
  intro f x a b value F X L ran
  unfold positiveCall at ran
  split at ran
  · split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨⟨root_step_ledger _ _ X L.1,fun q m => call_bound_mono (Nat.le_succ _) (L.2 q m)⟩,
        allocated_result_bound _ _ F⟩
    · cases ran
  · exact old_call_scope _ _ _ _ _ F X L ran

end Yulang.I146.C701.Covariant
