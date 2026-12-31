import Yulang.OpenStep

/-!
# Narrowing the value assignment of a passive comparison

Row coordinates remain fixed, including rows inside arrows. A value
variable may occur at positive positions of a producer and negative
positions of a demand. Arrow inputs reverse that direction. Records
are accepted here only when their values are independent of the
assignment, so no record spine invariant is required.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural

variable {m d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)
local notation "R" => RowTerm (Fin m)
local notation "M" => model d K
local notation "V" => Fin m → Ty d K

def closed : T → Bool
  | .var _ => false
  | .union x y | .inter x y | .pair x y | .record _ x y | .arrow x _ y _ =>
    closed x && closed y
  | .variant _ x => closed x
  | _ => true

def assign (r : Fin m → Directed.Row d K) (v : V) : Fin m → Comp M :=
  fun i => (v i, r i)

theorem row_assign (r : Fin m → Directed.Row d K) (v w : V) (x : R) :
    x.eval M (assign r v) = x.eval M (assign r w) := by
  induction x with
  | var | empty => rfl
  | join _ _ l k => rw [RowTerm.eval, RowTerm.eval, l, k]

theorem closed_value (r : Fin m → Directed.Row d K) (v w : V) {a : T}
    (h : closed a = true) : value (assign r v) a = value (assign r w) a := by
  induction a with
  | var => contradiction
  | base | bottom | top | emptyRecord => rfl
  | union _ _ l k | inter _ _ l k | pair _ _ l k | record _ _ _ l k | arrow _ _ _ _ l k =>
    obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
    have left := l hl
    have right := k hk
    unfold value at left right ⊢
    simp only [TyTerm.eval, left, right, row_assign r v w]
    rfl
  | variant _ _ ih =>
    have eq := ih h
    unfold value at eq ⊢
    rw [TyTerm.eval, TyTerm.eval, eq]

def monotone (p : Bool) : T → Bool
  | .var _ => p
  | .arrow x _ y _ => monotone (!p) x && monotone p y
  | .union x y | .inter x y | .pair x y => monotone p x && monotone p y
  | .variant _ x => monotone p x
  | t@(.record ..) => closed t
  | _ => true

theorem mono_value (r : Fin m → Directed.Row d K) {v w : V}
    (le : ∀ i, Subtype (v i) (w i)) {p : Bool} {a : T} (h : monotone p a = true) :
    if p then Subtype (value (assign r v) a) (value (assign r w) a)
    else Subtype (value (assign r w) a) (value (assign r v) a) := by
  induction a generalizing p with
  | var i =>
    change p = true at h
    subst p
    exact le i
  | base | bottom | top | emptyRecord => cases p <;> exact .refl _
  | record i x y =>
    rw [closed_value r v w (a := .record i x y) h]
    cases p <;> exact .refl _
  | variant _ _ ih => cases p <;> exact .variant (ih h)
  | union _ _ l k =>
    obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
    cases p <;> exact StructuralBase.union_mono (l hl) (k hk)
  | inter _ _ l k =>
    obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
    cases p <;> exact StructuralBase.inter_mono (l hl) (k hk)
  | pair _ _ l k =>
    obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
    cases p <;> exact .pair (l hl) (k hk)
  | arrow _ u _ z l k =>
    obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
    have row (a b : V) (x : R) : RowLe (x.eval M (assign r a)) (x.eval M (assign r b)) := by
      rw [row_assign r a b]
      exact row_refl _
    cases p with
    | true => exact .arrow (l hl) (row w v u) (k hk) (row v w z)
    | false => exact .arrow (l hl) (row v w u) (k hk) (row w v z)

def Job.passive (j : Job m) : Bool :=
  j.left.all (monotone true) && j.right.all (monotone false)

theorem Job.narrow (r : Fin m → Directed.Row d K) {v w : V}
    (le : ∀ i, Subtype (v i) (w i)) {j : Job m} (ok : j.passive = true)
    (sat : j.holds (assign r w)) : j.holds (assign r v) := by
  intro a ha b hb
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
  have l := mono_value r le (List.all_eq_true.mp left a ha)
  have k := mono_value r le (List.all_eq_true.mp right b hb)
  exact .trans l (.trans (sat a ha b hb) k)

end Yulang.OpenGraph
