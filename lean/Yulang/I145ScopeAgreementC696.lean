import Yulang.I145SyntacticFragmentC696
import Yulang.I144RelayRefinementC694

namespace Yulang.I145.C696.Scope
open Yulang.I144
open Yulang.I144.C693
open Yulang.I141.C675 (Resolved)

def mask (p r : Bool) (k j : Nat) : Bool :=
  if j = k then p else if j = k+1 then r else true

def accepts (p r : Bool) (u : Uses) : Prop :=
  (u.payload = true → p = true) ∧ (u.resume = true → r = true)

theorem lift_mask (p r : Bool) (k : Nat) :
    MaskedScope.lift (mask p r k) = mask p r (k+1) := by
  funext j
  cases j with
  | zero => simp [MaskedScope.lift,mask]
  | succ j => simp [MaskedScope.lift,mask]

theorem accepts_join (p r : Bool) (a b : Uses) :
    accepts p r (a.join b) ↔ accepts p r a ∧ accepts p r b := by
  constructor
  · intro both
    exact ⟨⟨fun yes => both.1 (Bool.or_eq_true_iff.mpr (.inl yes)),
      fun yes => both.2 (Bool.or_eq_true_iff.mpr (.inl yes))⟩,
      ⟨fun yes => both.1 (Bool.or_eq_true_iff.mpr (.inr yes)),
       fun yes => both.2 (Bool.or_eq_true_iff.mpr (.inr yes))⟩⟩
  · intro h
    exact ⟨fun yes => (Bool.or_eq_true_iff.mp yes).elim h.1.1 h.2.1,
      fun yes => (Bool.or_eq_true_iff.mp yes).elim h.1.2 h.2.2⟩

theorem accepts_var (p r : Bool) (k j : Nat) :
    mask p r k j = true ↔ accepts p r ⟨j == k,j == k+1,false⟩ := by
  by_cases eq : j = k
  · subst j
    simp [mask,accepts]
  · by_cases yes : j = k+1 <;> simp [mask,accepts,eq,yes]

theorem app_uses (k : Nat) (f a : Resolved s) :
    boundUses k (k+1) (.app f a) =
      if RelayScope.relay k f a then ⟨false,false,true⟩
      else (boundUses k (k+1) f).join (boundUses k (k+1) a) := by
  cases f <;> cases a <;> simp [RelayScope.relay,boundUses,Uses.join]

theorem allows_iff_flags (p r : Bool) (k : Nat) (e : Resolved s) :
    RelayScope.allows (mask p r k) k e = true ↔ accepts p r (boundUses k (k+1) e) := by
  induction e generalizing k with
  | var j => exact accepts_var p r k j
  | lit _ | emptyRecord => simp [RelayScope.allows,boundUses,accepts,Uses.none]
  | lam e hp => simpa [RelayScope.allows,boundUses,lift_mask,Nat.add_assoc] using hp (k+1)
  | app f a hf ha =>
    rw [app_uses]
    cases h : RelayScope.relay k f a with
    | true => simp [RelayScope.allows,h,accepts]
    | false => simp [RelayScope.allows,h,hf,ha,accepts_join]
  | pair a b ha hb | record _ a b ha hb =>
    simp [RelayScope.allows,boundUses,ha,hb,accepts_join]
  | letE a b ha hb =>
    simp [RelayScope.allows,boundUses,lift_mask,ha,hb,accepts_join,Nat.add_assoc]
  | branch a b c ha hb hc =>
    simp [RelayScope.allows,boundUses,ha,hb,hc,accepts_join]
  | handler perm op a b c ha hb hc =>
    simp [RelayScope.allows,boundUses,lift_mask,ha,hb,hc,accepts_join,Nat.add_assoc]
  | fst a ha | snd a ha | field _ a ha | variant _ a ha | request _ a ha | boundary _ a ha => exact ha k

theorem no_relay (k : Nat) (e : Resolved s) (allowed : Nat → Bool)
    (no : (boundUses k (k+1) e).relay = false) :
    RelayScope.allows allowed k e = MaskedScope.uses allowed e := by
  induction e generalizing k allowed with
  | var _ | lit _ | emptyRecord => rfl
  | lam e he => exact he (k+1) (MaskedScope.lift allowed) (by simpa [boundUses,Nat.add_assoc] using no)
  | app f a hf ha =>
    rw [app_uses] at no
    cases h : RelayScope.relay k f a with
    | true => simp [h] at no
    | false =>
      have ns : (boundUses k (k+1) f).relay = false ∧ (boundUses k (k+1) a).relay = false := by
        simpa [h,Uses.join,Bool.or_eq_false_iff] using no
      simp [RelayScope.allows,MaskedScope.uses,h,hf k allowed ns.1,ha k allowed ns.2]
  | pair a b ha hb | record _ a b ha hb =>
    have ns : (boundUses k (k+1) a).relay = false ∧ (boundUses k (k+1) b).relay = false := by
      simpa [boundUses,Uses.join,Bool.or_eq_false_iff] using no
    simp [RelayScope.allows,MaskedScope.uses,ha k allowed ns.1,hb k allowed ns.2]
  | letE a b ha hb =>
    have ns : (boundUses k (k+1) a).relay = false ∧ (boundUses (k+1) (k+1+1) b).relay = false := by
      simpa [boundUses,Uses.join,Bool.or_eq_false_iff,Nat.add_assoc] using no
    simp [RelayScope.allows,MaskedScope.uses,ha k allowed ns.1,hb (k+1) _ ns.2]
  | branch a b c ha hb hc =>
    have ns : ((boundUses k (k+1) a).relay = false ∧ (boundUses k (k+1) b).relay = false) ∧
      (boundUses k (k+1) c).relay = false := by
      simpa [boundUses,Uses.join,Bool.or_eq_false_iff] using no
    simp [RelayScope.allows,MaskedScope.uses,ha k allowed ns.1.1,hb k allowed ns.1.2,hc k allowed ns.2]
  | handler perm op a b c ha hb hc =>
    have ns : ((boundUses k (k+1) a).relay = false ∧ (boundUses (k+1) (k+1+1) b).relay = false) ∧
      (boundUses (k+2) (k+2+1) c).relay = false := by
      simpa [boundUses,Uses.join,Bool.or_eq_false_iff,Nat.add_assoc] using no
    simp [RelayScope.allows,MaskedScope.uses,ha k allowed ns.1.1,hb (k+1) _ ns.1.2,hc (k+2) _ ns.2]
  | fst a ha | snd a ha | field _ a ha | variant _ a ha | request _ a ha | boundary _ a ha =>
    exact ha k allowed no

end Yulang.I145.C696.Scope
