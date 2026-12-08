import Yulang.I144RelaySiteC693

/-! Correlated private variables need not obey separate interval extrema.
The only observations of the two varying binders admitted here are complete
relay subterms, and their model is invariant in every local assignment. -/
namespace Yulang.I144.C693.RelayScope
open CommonEffectRecursiveSource (Binding BindingTyping Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

theorem transport (S : List SemanticSignature) (e : Resolved s) (Γ Δ : List (Binding s))
    (accepted : Nat → Bool) (k : Nat) (action : Computation)
    (left : Site Γ k action) (right : Site Δ k action)
    (ok : allows accepted k e = true) (env : MaskedScope.Agree S accepted Γ Δ) (out : Computation) :
    Typing S Γ e.embed out ↔ Typing S Δ e.embed out := by
  induction e generalizing Γ Δ accepted k out with
  | var j => exact (Typing.var_iff _ _ _ _).trans ((env j ok out).trans (Typing.var_iff _ _ _ _).symm)
  | lit b => simp only [Resolved.embed,Typing.lit_iff]
  | emptyRecord => simp only [Resolved.embed,Typing.emptyRecord_iff]
  | lam a ia =>
    simp only [Resolved.embed,Typing.lam_iff,ia _ _ _ _ (left.push _) (right.push _) ok (env.copy _)]
  | app a b ia ib =>
    change (relay k a b || (allows accepted k a && allows accepted k b)) = true at ok
    cases tagged : relay k a b with
    | true =>
      obtain ⟨rfl,rfl⟩ := relay_shape k a b tagged
      exact (left.models S out).trans (right.models S out).symm
    | false =>
      rw [tagged,Bool.false_or] at ok
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Resolved.embed,Typing.app_iff,ia _ _ _ _ left right ha env,ib _ _ _ _ left right hb env]
  | pair a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Resolved.embed,Typing.pair_iff,ia _ _ _ _ left right ha env,ib _ _ _ _ left right hb env]
  | record tag a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Resolved.embed,Typing.record_iff,ia _ _ _ _ left right ha env,ib _ _ _ _ left right hb env]
  | letE a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    have polyHeads (c : Computation) :
        BindingTyping S (.poly a.embed Γ) c ↔ BindingTyping S (.poly a.embed Δ) c := by
      simp only [BindingTyping.poly_iff,ia _ _ _ _ left right ha env]
    have bodyMono (value result : Computation) :=
      ib _ _ _ _ (left.push (.mono value)) (right.push (.mono value)) hb (env.copy (.mono value)) result
    have bodyPoly :=
      ib _ _ _ _ (left.push (.poly a.embed Γ)) (right.push (.poly a.embed Δ)) hb (env.push _ _ polyHeads) out
    cases hv : a.embed.isValue
    · simp only [Resolved.embed,Typing.letComputed_iff _ _ _ _ _ hv,ia _ _ _ _ left right ha env,bodyMono]
    · simp only [Resolved.embed,Typing.letValue_iff _ _ _ _ _ hv,ia _ _ _ _ left right ha env,bodyMono,bodyPoly]
  | branch a b c ia ib ic =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.branch_iff,ia _ _ _ _ left right ha env,
      ib _ _ _ _ left right hb env,ic _ _ _ _ left right hc env]
  | fst a ia => simp only [Resolved.embed,Typing.fst_iff,ia _ _ _ _ left right ok env]
  | snd a ia => simp only [Resolved.embed,Typing.snd_iff,ia _ _ _ _ left right ok env]
  | field tag a ia => simp only [Resolved.embed,Typing.field_iff,ia _ _ _ _ left right ok env]
  | variant tag a ia => simp only [Resolved.embed,Typing.variant_iff,ia _ _ _ _ left right ok env]
  | request n a ia => simp only [Resolved.embed,Typing.request_iff,ia _ _ _ _ left right ok env]
  | boundary sc a ia => simp only [Resolved.embed,Typing.boundary_iff,ia _ _ _ _ left right ok env]
  | handler perm key a b c ia ib ic =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.handler_iff,ia _ _ _ _ left right ha env,
      ib _ _ _ _ (left.push _) (right.push _) hb (env.copy _),
      ic _ _ _ _ ((left.push _).push _) ((right.push _).push _) hc ((env.copy _).copy _)]

theorem shared_outer (S : List SemanticSignature) (Γ : List (Binding s)) (a b x y : Binding s) :
    MaskedScope.Agree S (mask 0) (a::b::Γ) (x::y::Γ) := by
  intro j yes out
  have both : j ≠ 0 ∧ j ≠ 0+1 := of_decide_eq_true yes
  cases j with
  | zero => exact (both.1 rfl).elim
  | succ j =>
    cases j with
    | zero => exact (both.2 rfl).elim
    | succ _ => rfl

end Yulang.I144.C693.RelayScope
