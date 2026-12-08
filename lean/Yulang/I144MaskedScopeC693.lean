import Yulang.I144GroundSchemaControlsC693

/-! A structural mask tracks observable lexical slots. In particular an
operation arm can be independent of its payload and continuation even
when its outer environment contains other saved polymorphic values. -/
namespace Yulang.I144.C693.MaskedScope
open CommonEffectRecursiveSource (Typing Binding BindingTyping BindingLookup SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)

def lift (mask : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => mask k

def uses (mask : Nat → Bool) : Resolved s → Bool
  | .var j => mask j
  | .lit _ | .emptyRecord => true
  | .lam a => uses (lift mask) a
  | .letE a b => uses mask a && uses (lift mask) b
  | .app a b | .pair a b | .record _ a b => uses mask a && uses mask b
  | .branch a b c => uses mask a && uses mask b && uses mask c
  | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a => uses mask a
  | .handler _ _ a b c => uses mask a && uses (lift mask) b && uses (lift (lift mask)) c

def Agree (S : List SemanticSignature) (mask : Nat → Bool) (Γ Δ : List (Binding s)) : Prop :=
  ∀ j, mask j = true → ∀ c, BindingLookup S Γ j c ↔ BindingLookup S Δ j c

theorem Agree.push {S : List SemanticSignature} {Γ Δ : List (Binding s)} {mask : Nat → Bool}
    (env : Agree S mask Γ Δ) (a b : Binding s)
    (changeHead : ∀ c, BindingTyping S a c ↔ BindingTyping S b c) :
    Agree S (lift mask) (a::Γ) (b::Δ) := by
  intro j pr c
  cases j with
  | zero => simpa [BindingLookup] using changeHead c
  | succ n => simpa only [BindingLookup,List.getElem?_cons_succ] using env n pr c

theorem Agree.copy {S : List SemanticSignature} {Γ Δ : List (Binding s)} {mask : Nat → Bool}
    (env : Agree S mask Γ Δ) (a : Binding s) : Agree S (lift mask) (a::Γ) (a::Δ) :=
  env.push a a (fun _ => Iff.rfl)

theorem transport (S : List SemanticSignature) (e : Resolved s) (Γ Δ : List (Binding s)) (mask : Nat → Bool)
    (use : uses mask e = true) (env : Agree S mask Γ Δ) (out : Computation) :
    Typing S Γ e.embed out ↔ Typing S Δ e.embed out := by
  induction e generalizing Γ Δ mask out with
  | var j =>
    exact (Typing.var_iff _ _ _ _).trans ((env j use out).trans (Typing.var_iff _ _ _ _).symm)
  | lit b => simp only [Resolved.embed,Typing.lit_iff]
  | emptyRecord => simp only [Resolved.embed,Typing.emptyRecord_iff]
  | lam a ia =>
    simp only [Resolved.embed,Typing.lam_iff,ia _ _ (lift mask) use (env.copy _)]
  | app a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.app_iff,ia _ _ mask safea env,ib _ _ mask safeb env]
  | pair a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.pair_iff,ia _ _ mask safea env,ib _ _ mask safeb env]
  | record tag a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.record_iff,ia _ _ mask safea env,ib _ _ mask safeb env]
  | letE a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    have polyHeads (c : Computation) :
        BindingTyping S (.poly a.embed Γ) c ↔ BindingTyping S (.poly a.embed Δ) c := by
      simp only [BindingTyping.poly_iff,ia _ _ mask safea env]
    have bodyMono (value result : Computation) :=
      ib _ _ (lift mask) safeb (env.copy (.mono value)) result
    have bodyPoly := ib _ _ (lift mask) safeb (env.push _ _ polyHeads) out
    cases hv : a.embed.isValue
    · simp only [Resolved.embed,Typing.letComputed_iff _ _ _ _ _ hv,ia _ _ mask safea env,bodyMono]
    · simp only [Resolved.embed,Typing.letValue_iff _ _ _ _ _ hv,ia _ _ mask safea env,bodyMono,bodyPoly]
  | branch a b c ia ib ic =>
    obtain ⟨ab,safec⟩ := Bool.and_eq_true_iff.mp use
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.branch_iff,ia _ _ mask safea env,ib _ _ mask safeb env,ic _ _ mask safec env]
  | fst a ia => simp only [Resolved.embed,Typing.fst_iff,ia _ _ mask use env]
  | snd a ia => simp only [Resolved.embed,Typing.snd_iff,ia _ _ mask use env]
  | field tag a ia => simp only [Resolved.embed,Typing.field_iff,ia _ _ mask use env]
  | variant tag a ia => simp only [Resolved.embed,Typing.variant_iff,ia _ _ mask use env]
  | request n a ia => simp only [Resolved.embed,Typing.request_iff,ia _ _ mask use env]
  | boundary sc a ia => simp only [Resolved.embed,Typing.boundary_iff,ia _ _ mask use env]
  | handler perm key a b c ia ib ic =>
    obtain ⟨ab,safec⟩ := Bool.and_eq_true_iff.mp use
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.handler_iff,ia _ _ mask safea env,
      ib _ _ (lift mask) safeb (env.copy _),ic _ _ (lift (lift mask)) safec ((env.copy _).copy _)]

def outerOnly : Nat → Bool
  | 0 | 1 => false
  | _ => true

theorem ignores_two (S : List SemanticSignature) (e : Resolved s) (ok : uses outerOnly e = true)
    (a b c d : Binding s) (Γ : List (Binding s)) (out : Computation) :
    Typing S (a::b::Γ) e.embed out ↔ Typing S (c::d::Γ) e.embed out := by
  apply transport S e _ _ outerOnly ok _ out
  intro j use x
  cases j with
  | zero => contradiction
  | succ j =>
    cases j with
    | zero => contradiction
    | succ k => rfl

end Yulang.I144.C693.MaskedScope
