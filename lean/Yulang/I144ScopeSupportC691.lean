import Yulang.I144ComposedValidationC691

/-! Exact dependence on source variables including saved let captures.
Closure is checked on the resolved source and is independent of inference. -/
namespace Yulang.I144.C691.ScopeSupport
open CommonEffectRecursiveSource (Typing Binding SemanticSignature BindingTyping BindingLookup)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)

def bounded (k : Nat) : Resolved s → Bool
  | .var j => decide (j < k)
  | .lit _ | .emptyRecord => true
  | .lam a => bounded (k+1) a
  | .app a b | .pair a b | .record _ a b => bounded k a && bounded k b
  | .letE a b => bounded k a && bounded (k+1) b
  | .branch a b c => bounded k a && bounded k b && bounded k c
  | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a => bounded k a
  | .handler _ _ a b c => bounded k a && bounded (k+1) b && bounded (k+2) c

theorem bounded_mono (e : Resolved s) {k l : Nat} (le : k ≤ l)
    (h : bounded k e = true) : bounded l e = true := by
  induction e generalizing k l with
  | var j => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) le)
  | lit | emptyRecord => rfl
  | lam e ih => exact ih (Nat.succ_le_succ le) h
  | fst e ih | snd e ih | field _ e ih | variant _ e ih | boundary _ e ih | request _ e ih =>
    exact ih le h
  | app a b ia ib | pair a b ia ib | record _ a b ia ib =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ia le u,ib le v⟩
  | letE a b ia ib =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ia le u,ib (Nat.succ_le_succ le) v⟩
  | branch a b c ia ib ic =>
    obtain ⟨ab,w⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ia le u,ib le v⟩,ic le w⟩
  | handler _ _ a b c ia ib ic =>
    obtain ⟨ab,w⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ia le u,ib (Nat.succ_le_succ le) v⟩,ic (Nat.add_le_add_right le 2) w⟩

def Agree (S : List SemanticSignature) (k : Nat) (Γ Δ : List (Binding s)) : Prop :=
  ∀ j, j < k → ∀ c, BindingLookup S Γ j c ↔ BindingLookup S Δ j c

theorem Agree.empty (S : List SemanticSignature) (Γ Δ : List (Binding s)) : Agree S 0 Γ Δ :=
  fun _ imposs _ => False.elim (Nat.not_lt_zero _ imposs)

theorem Agree.push {S : List SemanticSignature} {Γ Δ : List (Binding s)} {k : Nat}
    (env : Agree S k Γ Δ) (a b : Binding s)
    (changeHead : ∀ c, BindingTyping S a c ↔ BindingTyping S b c) :
    Agree S (k+1) (a::Γ) (b::Δ) := by
  intro j pr c
  cases j with
  | zero => simpa [BindingLookup] using changeHead c
  | succ n =>
    simpa only [BindingLookup,List.getElem?_cons_succ] using env n (Nat.lt_of_succ_lt_succ pr) c

theorem Agree.copy {S : List SemanticSignature} {Γ Δ : List (Binding s)} {k : Nat}
    (env : Agree S k Γ Δ) (a : Binding s) : Agree S (k+1) (a::Γ) (a::Δ) :=
  env.push a a (fun _ => Iff.rfl)

theorem transport (S : List SemanticSignature) (e : Resolved s) (Γ Δ : List (Binding s)) (k : Nat)
    (use : bounded k e = true) (env : Agree S k Γ Δ) (out : Computation) :
    Typing S Γ e.embed out ↔ Typing S Δ e.embed out := by
  induction e generalizing Γ Δ k out with
  | var j =>
    exact (Typing.var_iff _ _ _ _).trans ((env j (of_decide_eq_true use) out).trans (Typing.var_iff _ _ _ _).symm)
  | lit b => simp only [Resolved.embed,Typing.lit_iff]
  | emptyRecord => simp only [Resolved.embed,Typing.emptyRecord_iff]
  | lam a ia =>
    simp only [Resolved.embed,Typing.lam_iff,ia _ _ (k+1) use (env.copy _)]
  | app a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.app_iff,ia _ _ k safea env,ib _ _ k safeb env]
  | pair a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.pair_iff,ia _ _ k safea env,ib _ _ k safeb env]
  | record tag a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    simp only [Resolved.embed,Typing.record_iff,ia _ _ k safea env,ib _ _ k safeb env]
  | letE a b ia ib =>
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp use
    have polyHeads (c : Computation) :
        BindingTyping S (.poly a.embed Γ) c ↔ BindingTyping S (.poly a.embed Δ) c := by
      simp only [BindingTyping.poly_iff,ia _ _ k safea env]
    have bodyMono (value result : Computation) :=
      ib _ _ (k+1) safeb (env.copy (.mono value)) result
    have bodyPoly := ib _ _ (k+1) safeb (env.push _ _ polyHeads) out
    cases hv : a.embed.isValue
    · simp only [Resolved.embed,Typing.letComputed_iff _ _ _ _ _ hv,ia _ _ k safea env,bodyMono]
    · simp only [Resolved.embed,Typing.letValue_iff _ _ _ _ _ hv,ia _ _ k safea env,bodyMono,bodyPoly]
  | branch a b c ia ib ic =>
    obtain ⟨ab,safec⟩ := Bool.and_eq_true_iff.mp use
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.branch_iff,ia _ _ k safea env,ib _ _ k safeb env,ic _ _ k safec env]
  | fst a ia => simp only [Resolved.embed,Typing.fst_iff,ia _ _ k use env]
  | snd a ia => simp only [Resolved.embed,Typing.snd_iff,ia _ _ k use env]
  | field tag a ia => simp only [Resolved.embed,Typing.field_iff,ia _ _ k use env]
  | variant tag a ia => simp only [Resolved.embed,Typing.variant_iff,ia _ _ k use env]
  | request n a ia => simp only [Resolved.embed,Typing.request_iff,ia _ _ k use env]
  | boundary sc a ia => simp only [Resolved.embed,Typing.boundary_iff,ia _ _ k use env]
  | handler perm key a b c ia ib ic =>
    obtain ⟨ab,safec⟩ := Bool.and_eq_true_iff.mp use
    obtain ⟨safea,safeb⟩ := Bool.and_eq_true_iff.mp ab
    simp only [Resolved.embed,Typing.handler_iff,ia _ _ k safea env,
      ib _ _ (k+1) safeb (env.copy _),ic _ _ (k+2) safec ((env.copy _).copy _)]

theorem closed_env (S : List SemanticSignature) (e : Resolved s) (h : bounded 0 e = true)
    (Γ : List (Binding s)) (out : Computation) : Typing S Γ e.embed out ↔ Typing S [] e.embed out :=
  transport S e Γ [] 0 h (Agree.empty _ _ _) out

end Yulang.I144.C691.ScopeSupport
