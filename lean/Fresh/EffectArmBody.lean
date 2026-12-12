import Fresh.EffectArmScope

/-! A handler arm with an arbitrary let-polymorphic body. In its
    context, 0 is the continuation and 1 is the payload. A shallow
    continuation's result can differ from the handler's answer. -/
namespace Fresh.Effect.ArmScope
open Interval
open Named (Term eval)
open Universal (Agree assumptions)

structure Arm where
  outer : List Nat
  payload : Term
  reply : Term
  types : Interface
  body : LetPoly.Expr

namespace Arm

def context (a : Arm) : List Term :=
  .arr a.reply a.types.resumed :: a.payload :: a.types.captures

def check (a : Arm) (v : Center.Declarations) :=
  a.types.check a.outer && Universal.verifies v a.context a.body a.types.result

def checkAt (a : Arm) (v : Center.Declarations) (ρ : Named.Env) :=
  let fix := RankTwo.close a.outer ρ
  a.types.check a.outer && Universal.verifies v (a.context.map fix) a.body (fix a.types.result)

/-- Local instances may change the payload and the domain of k.
    All other visible types are interpreted in the enclosing environment. -/
def At (a : Arm) (v : Center.Declarations) (ρ : Named.Env) :=
  ∀ σ, Agree a.outer σ ρ →
    LetPoly.Typing v
      (LetPoly.mono (.arr (eval σ a.reply) (eval ρ a.types.resumed)) ::
        LetPoly.mono (eval σ a.payload) :: assumptions a.types.captures ρ)
      a.body (eval ρ a.types.result)

def Valid (a : Arm) (v) := a.types.Independent a.outer ∧ ∀ ρ, a.At v ρ

private theorem fixed {a : Arm} (scope : a.types.Independent a.outer)
    {σ ρ} (eq : Agree a.outer σ ρ) (v) :
    LetPoly.Typing v (assumptions a.context σ) a.body (eval σ a.types.result) ↔
      LetPoly.Typing v
        (LetPoly.mono (.arr (eval σ a.reply) (eval ρ a.types.resumed)) ::
          LetPoly.mono (eval σ a.payload) :: assumptions a.types.captures ρ)
        a.body (eval ρ a.types.result) := by
  obtain ⟨out,k,env,_⟩ := scope _ _ eq
  simp only [assumptions,context,List.map_cons,eval,out,k,env]

theorem check_exact (a : Arm) (v) : a.check v = true ↔ a.Valid v := by
  rw [check,Bool.and_eq_true,Interface.check_exact,Universal.verifies_exact]
  constructor
  · rintro ⟨scope,ok⟩
    exact ⟨scope,fun _ σ eq => (fixed scope eq v).mp (ok σ)⟩
  · rintro ⟨scope,ok⟩
    exact ⟨scope,fun σ => (fixed scope (σ := σ) (ρ := σ) (fun _ _ => rfl) v).mpr
      (ok σ σ (fun _ _ => rfl))⟩

theorem checkAt_exact (a : Arm) (v ρ) :
    a.checkAt v ρ = true ↔ a.types.Independent a.outer ∧ a.At v ρ := by
  simp only [checkAt,Bool.and_eq_true,Interface.check_exact,Universal.verifies_exact]
  have env (σ) : assumptions (a.context.map (RankTwo.close a.outer ρ)) σ =
      assumptions a.context (RankTwo.localType a.outer ρ σ) := by
    simp only [assumptions,List.map_map,Function.comp_def,RankTwo.close_exact]
  simp only [env,RankTwo.close_exact]
  constructor
  · rintro ⟨scope,ok⟩
    refine ⟨scope,fun σ eq => (fixed scope eq v).mp ?_⟩
    simpa only [RankTwo.recover eq] using ok σ
  · rintro ⟨scope,ok⟩
    exact ⟨scope,fun σ => (fixed scope (RankTwo.fixed _ ρ σ) v).mpr
      (ok _ (RankTwo.fixed _ ρ σ))⟩

theorem specialize (a : Arm) (v) : a.check v = true ↔ ∀ ρ, a.checkAt v ρ = true := by
  simp only [check_exact,checkAt_exact,Valid,forall_and]
  exact and_congr ⟨fun h _ => h,fun h => h (fun _ => .any)⟩ Iff.rfl

theorem reject_leak (a : Arm) (v) {t i} (slot : t ∈ a.types.exports)
    (localUse : i ∈ Universal.names t) (localName : i ∉ a.outer) : a.check v = false := by
  rw [check,a.types.reject _ slot localUse localName,Bool.false_and]

def twice (body : LetPoly.Expr) : Arm :=
  ⟨[1],Twice.endo (.var 0),Twice.endo (.var 0),⟨.var 1,[],.var 1,[]⟩,body⟩

theorem twice_exact (v body) :
    (twice body).check v = true ↔
      ∀ x r, LetPoly.Typing v [LetPoly.mono (.arr (Twice.endo x) r),LetPoly.mono (Twice.endo x)]
        body r := by
  rw [check,Bool.and_eq_true,Universal.verifies_exact]
  constructor
  · rintro ⟨_,ok⟩ x r
    exact ok (fun i => if i = 0 then x else r)
  · exact fun ok => ⟨rfl,fun σ => ok (σ 0) (σ 1)⟩

/-- Agreement with the earlier three constructors, without inspecting
    the body in the new checker. -/
theorem compatible (h : Twice.Arm) (v) :
    (twice h.body).check v = true ↔ h.count?.isSome = true := by
  rw [twice_exact,Twice.Arm.count_exact h v,Twice.Arm.generic_exact]
  constructor
  · intro ok x r
    exact ⟨_,_,⟨_,_,ok x r,Center.refl _ _⟩,Center.refl _ _⟩
  · intro ok x r
    cases h with
    | escape => exact False.elim (Twice.Arm.no_escape _ ok)
    | constant b => exact False.elim (Twice.Arm.no_constant _ _ ok)
    | iterate m =>
      exact ⟨Twice.endo x,r,⟨_,_,rfl,rfl,Center.refl _ _⟩,
        ⟨x,x,Twice.Arm.calls_typed v x r m,Center.refl _ _⟩,Center.refl _ _⟩

end Arm
end Fresh.Effect.ArmScope
