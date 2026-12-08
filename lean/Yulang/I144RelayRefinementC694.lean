import Yulang.I144PositiveSearchControlsC694

/-! Lexical refinement at ordinary observations composes with the
assignment-invariant relay observation. No universal arm is assumed. -/
namespace Yulang.I144.C694.RelayRefinement
open C693
open CommonEffectRecursiveSource (Binding BindingTyping BindingLookup Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)

def Observe (S : List SemanticSignature) (accepted : Nat → Bool) (Γ Δ : List (Binding s)) : Prop :=
  ∀ j, accepted j = true → ∀ out, BindingLookup S Γ j out → BindingLookup S Δ j out

theorem Observe.push {S : List SemanticSignature} {Γ Δ : List (Binding s)} {accepted : Nat → Bool}
    (env : Observe S accepted Γ Δ) (a b : Binding s)
    (head : ∀ c, BindingTyping S a c → BindingTyping S b c) :
    Observe S (MaskedScope.lift accepted) (a::Γ) (b::Δ) := by
  intro j ok out
  cases j with
  | zero => simpa [BindingLookup] using head out
  | succ j => simpa only [BindingLookup,List.getElem?_cons_succ] using env j ok out

theorem Observe.copy {S : List SemanticSignature} {Γ Δ : List (Binding s)} {accepted : Nat → Bool}
    (env : Observe S accepted Γ Δ) (a : Binding s) :
    Observe S (MaskedScope.lift accepted) (a::Γ) (a::Δ) :=
  env.push a a (fun _ h => h)

theorem transfer (S : List SemanticSignature) (e : Resolved s) (Γ Δ : List (Binding s))
    (accepted : Nat → Bool) (k : Nat) (action : Computation)
    (left : RelayScope.Site Γ k action) (right : RelayScope.Site Δ k action)
    (ok : RelayScope.allows accepted k e = true) (env : Observe S accepted Γ Δ)
    (out : Computation) :
    Typing S Γ e.embed out → Typing S Δ e.embed out := by
  induction e generalizing Γ Δ accepted k out with
  | var j =>
    intro h
    exact (Typing.var_iff _ _ _ _).mpr (env j ok out ((Typing.var_iff _ _ _ _).mp h))
  | lit b => intro h; cases h with | lit le => exact .lit le
  | emptyRecord => intro h; cases h with | emptyRecord le => exact .emptyRecord le
  | lam a ia =>
    intro h
    cases h with
    | lam body le => exact .lam (ia _ _ _ _ (left.push _) (right.push _) ok (env.copy _) _ body) le
  | app a b ia ib =>
    change (RelayScope.relay k a b || (RelayScope.allows accepted k a && RelayScope.allows accepted k b)) = true at ok
    cases tagged : RelayScope.relay k a b with
    | true =>
      obtain ⟨rfl,rfl⟩ := RelayScope.relay_shape k a b tagged
      exact (left.models S out).trans (right.models S out).symm |>.mp
    | false =>
      rw [tagged,Bool.false_or] at ok
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      intro h
      cases h with
      | app f x le =>
        exact .app (ia _ _ _ _ left right ha env _ f) (ib _ _ _ _ left right hb env _ x) le
  | pair a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    intro h
    cases h with
    | pair x y le => exact .pair (ia _ _ _ _ left right ha env _ x) (ib _ _ _ _ left right hb env _ y) le
  | record tag a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    intro h
    cases h with
    | record x y width le =>
      exact .record (ia _ _ _ _ left right ha env _ x) (ib _ _ _ _ left right hb env _ y) width le
  | letE a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    have polyHeads (c : Computation) :
        BindingTyping S (.poly a.embed Γ) c → BindingTyping S (.poly a.embed Δ) c := by
      intro h
      cases h with
      | poly value eff => exact .poly (ia _ _ _ _ left right ha env _ value) eff
    intro h
    cases h with
    | letValue shape x y =>
      exact .letValue shape (ia _ _ _ _ left right ha env _ x)
        (ib _ _ _ _ (left.push _) (right.push _) hb (env.push _ _ polyHeads) _ y)
    | letComputed x y le =>
      exact .letComputed (ia _ _ _ _ left right ha env _ x)
        (ib _ _ _ _ (left.push _) (right.push _) hb (env.copy _) _ y) le
  | branch a b c ia ib ic =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    intro h
    cases h with
    | branch x y z le =>
      exact .branch (ia _ _ _ _ left right ha env _ x) (ib _ _ _ _ left right hb env _ y)
        (ic _ _ _ _ left right hc env _ z) le
  | fst a ia =>
    intro h; cases h with
    | fst x le => exact .fst (ia _ _ _ _ left right ok env _ x) le
  | snd a ia =>
    intro h; cases h with
    | snd x le => exact .snd (ia _ _ _ _ left right ok env _ x) le
  | field tag a ia =>
    intro h; cases h with
    | field x le => exact .field (ia _ _ _ _ left right ok env _ x) le
  | variant tag a ia =>
    intro h; cases h with
    | variant x le => exact .variant (ia _ _ _ _ left right ok env _ x) le
  | request n a ia =>
    intro h; cases h with
    | request found x le row => exact .request found (ia _ _ _ _ left right ok env _ x) le row
  | boundary sc a ia =>
    intro h; cases h with
    | boundary x le row => exact .boundary (ia _ _ _ _ left right ok env _ x) le row
  | handler perm key a b c ia ib ic =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    intro h
    cases h with
    | handler found allowed x back arm val row =>
      exact .handler found allowed (ia _ _ _ _ left right ha env _ x)
        (ib _ _ _ _ (left.push _) (right.push _) hb (env.copy _) _ back)
        (fun l => ic _ _ _ _ ((left.push _).push _) ((right.push _).push _) hc
          ((env.copy _).copy _) _ (arm l)) val row

end Yulang.I144.C694.RelayRefinement
