import Yulang.I146SaturatedSchemeC698

/-! Full Common result-set comparison for the archived resolved callback.
The row-slice public annotation and the more permissive ordinary core
scheme are compared separately; no parser/elaborator theorem is assumed. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr)
open Yulang.I145.C697.Tail.Actual (input selected body)
open Yulang.I144
open C690.Interface (Typed)
open C695 (Receipt)
open C695.FamilyHandoff (run start authentic_models)
open Yulang.I143.C689
open Yulang.I143.C687

def resultCode (keys : List Nat) : CompTerm (Name Bool) :=
  saturatedCode keys (.pure (.base .unit)) false true .unit

theorem actual_callback_typed (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed selected v out ↔
      ∃ A tail, Comp.le Common.model (saturated [71] (.base .unit,Common.rowEmpty) A .unit tail) out := by
  change Typing [FixedSend.sig 71 (v 0)] [] (.lam body) out ↔ _
  exact lambda_relay_models _ .all 0 (FixedSend.sig 71 (v 0)) rfl rfl
    (fun _ _ => Typing.lit_iff _ _ _ _) _ out

theorem full_callback_verified : ∃ z : Readback Bool, checked [71] (resultCode [71]) = some z := ⟨_,rfl⟩

theorem full_callback_actual_models :
    ∃ (r : Receipt selected) (z : Readback Bool),
      run input = .resumed r ∧ start input = .deferred r.before ∧
      checked [71] (resultCode [71]) = some z ∧
      ∀ (v : Fin 1 → Common.Ty) (out : Computation),
        (r.before.Holds v out ↔ ∃ p, z.Up 1 p out) ∧
        (r.plan.Up v out ↔ ∃ p, z.Up 1 p out) := by
  obtain ⟨r,got,_,_,_⟩ := Yulang.I145.C697.Tail.Actual.actual_resumed_row_slice
  obtain ⟨z,proof⟩ := full_callback_verified
  have authentic := authentic_models input r got
  refine ⟨r,z,got,authentic.1,proof,fun v out => ?_⟩
  have covers := (actual_callback_typed v out).trans
    (checked_saturated_quantifiers [71] .unit z proof 1 out)
  have equal := (C690.Rejection.deferred_models r.before v out).trans covers
  exact ⟨equal,(authentic.2 v out).symm.trans equal⟩

def noPermission : SymbolicEntry.Input 1 :=
  {input with ast := .lam (.handler (.only []) 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))}

theorem permission_ast_no_type (v : Fin 1 → Common.Ty) (out : Computation) :
    ¬ Typed (C690.Fragment.Program.family (s := 1) noPermission) v out := by
  intro t
  change Typing [FixedSend.sig 71 (v 0)] [] (.lam (.handler (.only []) 0
    (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))) out at t
  obtain ⟨a,b,h,_⟩ := (Typing.lam_iff _ _ _ _).mp t
  obtain ⟨d,hit,permission,_⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
  have exactSig : d = FixedSend.sig 71 (v 0) := Option.some.inj hit.symm
  subst d
  cases permission

#guard (checked [71] (resultCode [71])).isSome
#guard (checked [] (resultCode [71])).isNone

end Yulang.I146.C698.Shared
