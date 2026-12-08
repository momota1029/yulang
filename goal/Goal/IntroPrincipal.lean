import Goal.Impl
import Goal.IntroCorePrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.IntroPrincipal

open Intro

theorem inferFast_principal_on_intro (env : Env) (expr : Expr) (out : MonoTy)
    (supported : IntroForm expr) (typed : Typing env expr out) :
    ∃ result instanceType, Impl.inferFast env expr = .ok result ∧
      result.Instance instanceType ∧ Subtype instanceType out := by
  cases expr with
  | lit value =>
    exact ⟨Impl.literalScheme value, Impl.literalTy Empty value,
      rfl, Impl.literal_principal_instance env value out typed⟩
  | var i =>
    obtain ⟨result, ty, hit, h, lower⟩ := compile_principal env (.var i) out supported typed
    exact ⟨result, ty, by simp [Impl.inferFast, Impl.inferIntro, hit], h,lower⟩
  | lam e =>
    obtain ⟨result, ty, hit, h, lower⟩ := compile_principal env (.lam e) out supported typed
    exact ⟨result, ty, by simp [Impl.inferFast, Impl.inferIntro, hit], h,lower⟩
  | _ => exact False.elim supported

theorem infer_principal_on_intro (env : Env) (expr : Expr) (out : MonoTy)
    (supported : IntroForm expr) (typed : Typing env expr out) :
    ∃ result instanceType, Impl.infer env expr = .ok result ∧
      result.Instance instanceType ∧ Subtype instanceType out := by
  obtain ⟨scheme,ty,fast,inst,lower⟩ := inferFast_principal_on_intro env expr out supported typed
  exact ⟨scheme,ty,Impl.keepBase env expr scheme (by simp [Impl.inferBase,fast]),inst,lower⟩

end Yulang.Goal.IntroPrincipal
