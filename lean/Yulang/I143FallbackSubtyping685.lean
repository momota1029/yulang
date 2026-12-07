import Yulang.I143SelfResume685

namespace Yulang.I143.C685.FallbackSubtyping
open Common (Ty)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C684

abbrev Term (n : Nat) (α : Type) := TyTerm (α ⊕ Fin n)

inductive Cert (n : Nat) (α : Type) : Term n α → Term n α → Type where
  | bottom (b : Term n α) : Cert n α .bottom b
  | top (a : Term n α) : Cert n α a .top
  | var (v : Fin n) : Cert n α (.var (.inr v)) (.var (.inr v))
  | base (s : Yulang.Inference.Base) : Cert n α (.base s) (.base s)
  | unionLeft {a b c} : Cert n α a c → Cert n α b c → Cert n α (.union a b) c
  | interRight {a b c} : Cert n α a b → Cert n α a c → Cert n α a (.inter b c)
  | firstMeet {a b c} : Cert n α a c → Cert n α (.inter a b) c
  | lastMeet {a b c} : Cert n α b c → Cert n α (.inter a b) c
  | firstJoin {a b c} : Cert n α a b → Cert n α a (.union b c)
  | lastJoin {a b c} : Cert n α a c → Cert n α a (.union b c)
  | pair {a b c d} : Cert n α a c → Cert n α b d → Cert n α (.pair a b) (.pair c d)
  | variant {a b} (l : Nat) : Cert n α a b → Cert n α (.variant l a) (.variant l b)
  | arrow {a b c d} : Cert n α c a → Cert n α b d →
      Cert n α (.arrow a .empty b .empty) (.arrow c .empty d .empty)

variable {n : Nat} {α : Type}

theorem Cert.sound {a b : Term n α} (p : Cert n α a b) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Subtype (a.eval Common.model (localEnv e ls)) (b.eval Common.model (localEnv e ls)) := by
  induction p with
  | bottom => exact CommonEffectTypeNormalisation.bottom_subtype _
  | top => exact CommonEffectTypeNormalisation.subtype_top _
  | var | base => exact Common.subtype_refl _
  | unionLeft p q hp hq => exact (Common.common_union_is_join _ _ _).mpr ⟨hp,hq⟩
  | interRight p q hp hq => exact (Common.common_inter_is_meet _ _ _).mpr ⟨hp,hq⟩
  | firstMeet p hp =>
    exact Common.subtype_trans (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1) hp
  | lastMeet p hp =>
    exact Common.subtype_trans (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2) hp
  | firstJoin p hp =>
    exact Common.subtype_trans hp (((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1)
  | lastJoin p hp =>
    exact Common.subtype_trans hp (((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).2)
  | pair p q hp hq => exact (Common.common_pair_iff _ _ _ _).mpr ⟨hp,hq⟩
  | variant l p hp => exact (Common.common_variant_iff _ _ _).mpr hp
  | arrow p q hp hq => exact C679.ArrowJoin.arrow_mono _ _ hp hq

def size : Term n α → Nat
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b
    | .arrow a _ b _ => 1 + size a + size b
  | .variant _ a | .required _ a => 1 + size a
  | _ => 1

def derive : (fuel : Nat) → (a b : Term n α) → Option (Cert n α a b)
  | 0, _, _ => none
  | _+1, .bottom, b => some (.bottom b)
  | _+1, a, .top => some (.top a)
  | k+1, .union a b, c => do
      let p ← derive k a c
      let q ← derive k b c
      some (.unionLeft p q)
  | k+1, a, .inter b c => do
      let p ← derive k a b
      let q ← derive k a c
      some (.interRight p q)
  | k+1, .inter a b, c =>
      ((derive k a c).map Cert.firstMeet).orElse fun _ =>
        (derive k b c).map Cert.lastMeet
  | k+1, a, .union b c =>
      ((derive k a b).map Cert.firstJoin).orElse fun _ =>
        (derive k a c).map Cert.lastJoin
  | _+1, .var (.inr x), .var (.inr y) =>
      if h : x = y then some (by subst y; exact .var x) else none
  | _+1, .base a, .base b =>
      if h : a = b then some (by subst b; exact .base a) else none
  | k+1, .pair a b, .pair c d => do
      let p ← derive k a c
      let q ← derive k b d
      some (.pair p q)
  | k+1, .variant l a, .variant j b =>
      if h : l = j then (derive k a b).map (fun v => by subst j; exact .variant l v) else none
  | k+1, .arrow a .empty b .empty, .arrow c .empty d .empty => do
      let p ← derive k c a
      let q ← derive k b d
      some (.arrow p q)
  | _+1, _, _ => none

def certify (a b : Term n α) : Option (Cert n α a b) := derive (size a + size b) a b

end Yulang.I143.C685.FallbackSubtyping
