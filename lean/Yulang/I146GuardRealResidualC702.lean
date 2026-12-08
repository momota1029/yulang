import Yulang.I146GuardLexicalControlsC702
/-! Retain the prior populated or deferred result where the atomic
trial has no owning call result. No fresh rejection is introduced. -/
namespace Yulang.I146.C702.Guard.Mixed
set_option maxHeartbeats 1000000
open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Call Port base)
open Yulang.I146.C699.Local.Higher (Val)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C701.Signed.Higher (signedCall knownSlices)
open Yulang.I143.C679.LetEta (comp_refl pure)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.Common (rowEmpty subtype_refl)

def plainBoolean : Computation := pure (.base .bool)
def plainUnit : Computation := pure (.base .unit)
def plainResult : Computation := pure (Comp.arrow Common.model plainBoolean plainUnit)

theorem unsupported_unowned_guard_is_still_declaratively_typable :
    Declarative freeValueGuard plainResult := by
  change Typing [] ([] : List (Binding 1)) (.lam (.branch (.var 0) (.lit .unit) (.lit .unit))) _
  apply Typing.lam (a := plainBoolean) (b := plainUnit) _ (comp_refl _)
  refine Typing.branch (eg := rowEmpty) (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _))
    (.lit (comp_refl _)) ?_
  exact ⟨(union_le_iff _ _ _).mpr ⟨subtype_refl _,subtype_refl _⟩,
    fun _ h => h.elim False.elim (fun h => h.elim False.elim False.elim)⟩

theorem an_unowned_formal_still_uses_its_older_checked_route :
    let p : Program 1 1 := .ground freeValueGuard
    display (n := 1) freeValueGuard = none ∧ ∃ q : Yulang.I144.C690.Interface.Scheme p,
      advance knownSlices p (prepare p) = .returned [q] ∧ q.Up () plainResult := by
  let p : Program 1 1 := .ground freeValueGuard
  have supported : knownSlices.test p = true := rfl
  have checked := task_support_makes_single_checked_result knownSlices p (prepare p) (original p) rfl supported
  exact ⟨rfl,knownSlices.scheme p supported,checked.1,(checked.2 () _).mp
    ((deferred_models (original p) () _).mpr unsupported_unowned_guard_is_still_declaratively_typable)⟩

def unionGuard : Input 1 :=
  ⟨[],[],.lam (.branch (.branch (.app (.var 0) (.lit .unit)) (.app (.var 0) (.lit .bool))
      (.app (.var 0) (.lit .int))) (.var 0) (.var 0))⟩

def trivialRoot : Computation := pure .bottom
def unionGuardResult : Computation := pure (Comp.arrow Common.model trivialRoot trivialRoot)

theorem union_guard_is_typable : Declarative unionGuard unionGuardResult := by
  change Typing [] ([] : List (Binding 1)) (.lam (.branch
    (.branch (.app (.var 0) (.lit .unit)) (.app (.var 0) (.lit .bool)) (.app (.var 0) (.lit .int)))
    (.var 0) (.var 0))) _
  let Γ : List (Binding 1) := [.mono trivialRoot]
  have guard (b : Base) : Typing [] Γ (.app (.var 0) (.lit b)) plainBoolean := by
    refine .app (a := pure (.base b)) (b := plainBoolean) (ef := rowEmpty) ?_ (.lit (comp_refl _)) ?_
    · exact .var rfl (.mono ⟨Yulang.CommonEffectTypeNormalisation.bottom_subtype _,Common.rowLe_refl _⟩)
    · exact ⟨subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  have inner : Typing [] Γ
    (.branch (.app (.var 0) (.lit .unit)) (.app (.var 0) (.lit .bool)) (.app (.var 0) (.lit .int)))
    plainBoolean := by
    refine .branch (eg := rowEmpty) (guard .unit) (guard .bool) (guard .int) ?_
    exact ⟨(union_le_iff _ _ _).mpr ⟨subtype_refl _,subtype_refl _⟩,
      fun _ h => h.elim False.elim (fun q => q.elim False.elim False.elim)⟩
  apply Typing.lam (a := trivialRoot) (b := trivialRoot) _ (comp_refl _)
  refine Typing.branch (eg := rowEmpty) inner (.var rfl (.mono (comp_refl _))) (.var rfl (.mono (comp_refl _))) ?_
  exact ⟨(union_le_iff _ _ _).mpr ⟨subtype_refl _,subtype_refl _⟩,
    fun _ h => h.elim False.elim (fun h => h.elim False.elim False.elim)⟩

theorem compound_guard_keeps_the_actual_typed_residual :
    let p : Program 1 1 := .ground unionGuard
    display (n := 1) unionGuard = none ∧
      advance knownSlices p (prepare p) = prepare p ∧ (original p).Holds () unionGuardResult := by
  let p : Program 1 1 := .ground unionGuard
  have yes := (deferred_models (original p) () _).mpr union_guard_is_typable
  exact ⟨rfl,(keeping_actual_unhandled_models knownSlices p (prepare p) (original p) rfl rfl () _ yes).1,yes⟩

end Yulang.I146.C702.Guard.Mixed
