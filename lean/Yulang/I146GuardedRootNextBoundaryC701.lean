import Yulang.I146JointOutwardReadbackC701

/-! A concrete next test after simple and outward captures. The
duplicated Boolean branch has exactly the bare root's declarative
input models. The generic Boolean constructor case now reads it; a
computed effectful guard still needs a value constraint. -/
namespace Yulang.I146.C701.Joint

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.SelfDemand (retainedRootSelf)
open Yulang.I146.C701.Signed.Higher (knownSlices)
open Yulang.I146.C701.Covariant (negative_capture_has_a_declared_result)
open Yulang.I145.C696.Structural (CandidateF)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Common (rowEmpty subtype_trans rowLe_refl)

def repeated : Expr s := .branch (.lit .bool) (.var 0) (.var 0)

def guardedSource : Input 1 := ⟨[],[],.lam (.app (.var 0) (.branch (.lit .bool) (.var 0) (.var 0)))⟩

theorem repeated_guard_argument_is_the_root (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) repeated out ↔ Comp.le Common.model x out := by
  change Typing [] ([.mono x] : List (Binding s)) (.branch (.lit .bool) (.var 0) (.var 0)) out ↔ _
  rw [Typing.branch_iff]
  constructor
  · rintro ⟨e,a,b,g,l,r,up⟩
    have L := (mono_var (v := x) (i := 0) rfl).mp l
    exact ⟨subtype_trans L.1 ((union_le_iff _ _ _).mp up.1).1,
      fun p seen => up.2 p (.inr (.inl (L.2 p seen)))⟩
  · intro above
    refine ⟨rowEmpty,x,x,.lit (comp_refl _),.var rfl (.mono (comp_refl _)),
      .var rfl (.mono (comp_refl _)),?_⟩
    exact ⟨(union_le_iff _ _ _).mpr ⟨above.1,above.1⟩,
      fun p seen => seen.elim False.elim (fun y => y.elim (above.2 p) (above.2 p))⟩

theorem replacing_repeated_guard_by_root_preserves_all_results (out : Computation) :
    Declarative guardedSource out ↔ Declarative retainedRootSelf out := by
  change Typing [] [] (.lam (.app (.var 0) (repeated (s := 1)))) out ↔
    Typing [] [] (.lam (.app (.var 0) (.var 0))) out
  rw [Typing.lam_iff,Typing.lam_iff]
  refine exists_congr fun x => exists_congr fun b => and_congr ?_ Iff.rfl
  exact (exact_call_shape (Γ := [.mono x]) (fun _ => mono_var (v := x) (i := 0) rfl)
    (repeated_guard_argument_is_the_root x) b).trans
    (exact_call_shape (Γ := [.mono x]) (fun _ => mono_var (v := x) (i := 0) rfl)
      (fun _ => mono_var (v := x) (i := 0) rfl) b).symm

def raw : Computation := (.bottom,rowEmpty)
def unitResult : Computation := (.base .unit,rowEmpty)
def guardedWitness : Computation := fnValue raw (evalRows raw.2 unitResult) rowEmpty

theorem guarded_source_is_typed : Declarative guardedSource guardedWitness := by
  apply (replacing_repeated_guard_by_root_preserves_all_results _).mpr
  change Typing [] [] (.lam (.app (.var 0) (.var 0))) _
  apply Typing.lam (a := raw) (b := evalRows raw.2 unitResult) _ (comp_refl _)
  exact .app (a := raw) (b := unitResult) (ef := raw.2)
    (.var rfl (.mono ⟨bottom_subtype _,rowLe_refl _⟩)) (.var rfl (.mono (comp_refl _))) (comp_refl _)

theorem preserved_models_at_actual_boolean_branch :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port 1), display guardedSource = some r ∧
      ∀ out, Declarative guardedSource out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,h,all⟩ := Yulang.I146.C700.SelfDemand.explicit_self_plan_checked_exact
  have ran : draft (n := 1) guardedSource = some
      ⟨[],Yulang.I146.C700.SelfDemand.representedSelf⟩ := rfl
  exact ⟨r,by rw [display,ran]; exact h,
    fun out => (replacing_repeated_guard_by_root_preserves_all_results out).trans (all out)⟩

def computedGuard : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.branch (.app (.var 0) (.lit .unit)) (.var 0) (.var 0)))⟩

theorem computed_guard_is_declaratively_typed : Declarative computedGuard guardedWitness := by
  change Typing [] [] (.lam (.app (.var 0) (.branch (.app (.var 0) (.lit .unit)) (.var 0) (.var 0)))) _
  apply Typing.lam (a := raw) (b := evalRows raw.2 unitResult) _ (comp_refl _)
  apply Typing.app (a := raw) (b := unitResult) (ef := raw.2)
  · exact .var rfl (.mono ⟨bottom_subtype _,rowLe_refl _⟩)
  · refine .branch (eg := rowEmpty) ?_ (.var rfl (.mono (comp_refl _))) (.var rfl (.mono (comp_refl _))) ?_
    · refine .app (a := unitResult) (b := (.base .bool,rowEmpty)) (ef := rowEmpty)
        (.var rfl (.mono ⟨bottom_subtype _,rowLe_refl _⟩)) (.lit (comp_refl _)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
    · exact ⟨(union_le_iff _ _ _).mpr ⟨bottom_subtype _,bottom_subtype _⟩,
        fun _ h => h.elim False.elim (fun m => m.elim False.elim False.elim)⟩
  · exact comp_refl _

theorem next_boundary_is_the_computed_guard :
    CandidateF (Program.ground (n := 1) computedGuard) ∧ display (n := 1) computedGuard = none ∧
      knownSlices.test (Program.ground (n := 1) computedGuard) = false :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem uncovered_branch_keeps_its_real_residual :
    let p : Program 1 1 := .ground computedGuard
    advance knownSlices p (prepare p) = prepare p ∧ (original p).Holds () guardedWitness := by
  let p : Program 1 1 := .ground computedGuard
  have h := (deferred_models (original p) () _).mpr computed_guard_is_declaratively_typed
  exact ⟨(keeping_actual_unhandled_models knownSlices p (prepare p) (original p) rfl rfl () _ h).1,h⟩

end Yulang.I146.C701.Joint
