import Yulang.I144MaskedScopeC693

/-! The continuation and payload must remain linked. A saturated relay at
any lexical depth has the same computation as its captured action, if
its payload's type is included in the continuation's domain. -/
namespace Yulang.I144.C693.RelayScope
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

structure Site (Γ : List (Binding s)) (k : Nat) (action : Computation) where
  payload : Common.Ty
  domain : Common.Ty
  admits : Common.Subtype payload domain
  valueSlot : Γ[k]? = some (.mono (pure payload))
  callSlot : Γ[k+1]? = some (.mono (pure (Comp.arrow Common.model (pure domain) action)))

def Site.push {Γ : List (Binding s)} (place : Site Γ k action) (a : Binding s) : Site (a::Γ) (k+1) action :=
  ⟨place.payload,place.domain,place.admits,place.valueSlot,place.callSlot⟩

theorem left_empty_row (r : Common.Row) : Common.rowJoin Common.rowEmpty r = r := by
  funext j
  apply propext
  exact ⟨fun h => h.elim False.elim id,Or.inr⟩

theorem Site.models (site : Site Γ k action) (S : List SemanticSignature) (out : Computation) :
    Typing S Γ (.app (.var (k+1)) (.var k)) out ↔ Comp.le Common.model action out := by
  have funMin (out : Computation) := Yulang.I143.C679.PurePairLet.mono_var
    (sig := S) (v := pure (Comp.arrow Common.model (pure site.domain) action)) (out := out) site.callSlot
  have argMin (out : Computation) := Yulang.I143.C679.PurePairLet.mono_var (sig := S) (v := pure site.payload) (out := out) site.valueSlot
  have exactCall := C690.ApplicationComposition.exact S Γ _ _
    (pure site.domain) action (pure site.payload) Common.rowEmpty funMin argMin out
  have fit : Comp.le Common.model (pure site.payload) (pure site.domain) := ⟨site.admits,Common.rowLe_refl _⟩
  unfold C690.ApplicationComposition.result at exactCall
  exact exactCall.trans ⟨fun h => ⟨h.2.1,fun j r => h.2.2 j (.inr r)⟩,
    fun h => ⟨fit,h.1,fun j r => r.elim False.elim (h.2 j)⟩⟩

def relay (k : Nat) (f x : Resolved s) : Bool :=
  match f,x with
  | .var i,.var j => decide (i = k+1 ∧ j = k)
  | _,_ => false

theorem relay_shape (k : Nat) (f x : Resolved s) (h : relay k f x = true) :
    f = .var (k+1) ∧ x = .var k := by
  cases f <;> cases x <;> simp only [relay,Bool.false_eq_true] at h
  all_goals try contradiction
  rename_i i j
  obtain ⟨first,last⟩ := of_decide_eq_true h
  exact ⟨congrArg Resolved.var first,congrArg Resolved.var last⟩

def mask (k : Nat) (j : Nat) : Bool := decide (j ≠ k ∧ j ≠ k+1)

def allows (accepted : Nat → Bool) (k : Nat) : Resolved s → Bool
  | .var j => accepted j
  | .lit _ | .emptyRecord => true
  | .lam a => allows (MaskedScope.lift accepted) (k+1) a
  | .app f a => relay k f a || (allows accepted k f && allows accepted k a)
  | .letE a b => allows accepted k a && allows (MaskedScope.lift accepted) (k+1) b
  | .pair a b | .record _ a b => allows accepted k a && allows accepted k b
  | .branch a b c => allows accepted k a && allows accepted k b && allows accepted k c
  | .fst a | .snd a | .variant _ a | .field _ a | .request _ a | .boundary _ a => allows accepted k a
  | .handler _ _ a b c => allows accepted k a && allows (MaskedScope.lift accepted) (k+1) b &&
      allows (MaskedScope.lift (MaskedScope.lift accepted)) (k+2) c

end Yulang.I144.C693.RelayScope
