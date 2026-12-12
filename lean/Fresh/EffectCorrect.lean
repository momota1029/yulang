import Fresh.EffectEval

/-! Equality is of full trees, including every continuation and each
    function returned inside a value, at every enclosing position. -/
namespace Fresh.Effect
open Env (put across)
variable {n i : Nat} {Γ : List Shape} {a b : Shape}

theorem cross_bind {p q : Zone n} {t : Run n a} {f g : Val n a → Run n b}
    (ok : ∀ x, cross p q b (f x) = g (carry p q a x)) :
    cross p q b (t.bind f) = (cross p q a t).bind g :=
  Trace.map_bind _ _ _ _ _ _ _ ok

theorem plain_app (p q : Zone n) (f : Val n (.plain a b)) (x : Val n a) :
    cross p q b (f x) = carry p q (.plain a b) f (carry p q a x) := by
  simp only [carry,carry_back,cross]

theorem consumer_app (p q : Zone n) (f : Val n (.handler a b)) (x : Run n a) :
    cross p q b (f x) = carry p q (.handler a b) f (cross p q a x) := by
  change _ = cross p q b (f (cross q p a (cross p q a x)))
  rw [cross_back]

namespace Expr

theorem correct (e : Expr Γ a i) (s : Layout i n) (z : Zone n) (σ : Env n Γ) :
    cross root z a (reference e s z σ) = compile e s z (across root z σ) := by
  induction e generalizing z with
  | var => rfl
  | lit => rfl
  | send key x ih =>
    simp only [reference,compile,← ih]
    apply cross_bind
    intro v
    simp only [cross,Trace.map,relative]; rfl
  | branch test x yes no hx hy hn =>
    simp only [reference,compile,← hx]
    apply cross_bind
    intro v
    change _ = if test v then _ else _
    cases test v
    · exact hn _ _ _
    · exact hy _ _ _
  | pair x y hx hy =>
    simp only [reference,compile,← hx,← hy]
    apply cross_bind
    intro u
    apply cross_bind
    intro v
    rfl
  | fst x ih =>
    simp only [reference,compile,← ih]
    exact cross_bind fun _ => rfl
  | snd x ih =>
    simp only [reference,compile,← ih]
    exact cross_bind fun _ => rfl
  | bind x y hx hy =>
    simp only [reference,compile,← hx]
    apply cross_bind
    intro u
    rw [hy,Env.put_across]
    rfl
  | @fn a Γ b i body ih =>
    simp only [reference,compile,cross,Trace.map]
    apply congrArg Trace.ret
    funext x
    change cross root z b (reference body s z (put σ (.ret (carry z root a x)))) = _
    rw [ih,Env.put_across]
    simp only [cross,Trace.map,carry_back]
  | @consumer a Γ b i body ih =>
    simp only [reference,compile,cross,Trace.map]
    apply congrArg Trace.ret
    funext t
    change cross root z b (reference body s z (put σ (cross z root a t))) = _
    rw [ih,Env.put_across,cross_back]
  | call f x hf hx =>
    simp only [reference,compile,← hf,← hx]
    exact cross_bind fun _ => consumer_app _ _ _ _
  | pipe x f hx hf =>
    simp only [reference,compile,← hf,← hx]
    exact cross_bind fun _ => cross_bind fun _ => plain_app _ _ _ _
  | pass use f hu hf =>
    simp only [reference,compile,← hu,← hf]
    apply cross_bind
    intro h
    apply cross_bind
    intro g
    rw [← force_cross root z _ _ g]
    exact plain_app root z h (force g)
  | region mask body ih =>
    simp only [reference,compile,Env.compose,← ih,cross_comp]
  | handle key test x arm hx ha =>
    simp only [reference,compile,← hx]
    apply Trace.map_handle _ (relative z key)
    · intro u; rfl
    · intro v k
      have h := ha (right s) z (put (put σ (.ret k)) (.ret v))
      simp only [Env.put_across,cross,Trace.map,carry] at h
      exact h

theorem closed (e : Expr [] a i) : e.run = reference e id root Env.empty := by
  have h := correct e id root Env.empty
  rw [cross_self] at h
  have eq : across (root : Zone i) root Env.empty = Env.empty := by
    funext s x; cases x
  rw [eq] at h
  exact h.symm

end Expr
end Fresh.Effect
