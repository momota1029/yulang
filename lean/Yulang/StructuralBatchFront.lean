import Yulang.StructuralForced

/-!
# Exposing the mandatory outer comparisons of a batch

A producer union contributes both operands, as does a demand
intersection. Bottom producers and top demands add no obligation.
All other heads stay opaque. The accumulator preserves left-to-right
order and does not construct the Cartesian product.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

def Cross (xs ys : List T) := ∀ a ∈ xs, ∀ b ∈ ys, Subtype a b

def weight (xs : List T) : Nat := (xs.map nodes).sum

theorem weight_cons (x : T) (xs : List T) : weight (x :: xs) = nodes x + weight xs := by
  simp [weight]

def frontAcc (pol : Bool) (t : T) (tail : List T) : List T :=
  match pol, t with
  | true, .union x y | false, .inter x y => frontAcc pol x (frontAcc pol y tail)
  | true, .bottom | false, .top => tail
  | _, _ => t :: tail

def front (pol : Bool) (xs : List T) : List T := xs.foldr (frontAcc pol) []

private def against (pol : Bool) (y x : T) : Prop :=
  if pol then Subtype x y else Subtype y x

private theorem acc_against (pol : Bool) (x y : T) (tail : List T) :
    (∀ z ∈ frontAcc pol x tail, against pol y z) ↔
      against pol y x ∧ ∀ z ∈ tail, against pol y z := by
  induction x generalizing tail with
  | union a b l r =>
    cases pol with
    | true =>
      rw [frontAcc, l, r, ← and_assoc]
      exact and_congr (StructuralBase.union_is_join a b y).symm Iff.rfl
    | false => exact List.forall_mem_cons
  | inter a b l r =>
    cases pol with
    | false =>
      rw [frontAcc, l, r, ← and_assoc]
      exact and_congr (StructuralBase.inter_is_meet a b y).symm Iff.rfl
    | true => exact List.forall_mem_cons
  | bottom =>
    cases pol with
    | true => exact (and_iff_right (show against true y .bottom from .bottom y)).symm
    | false => exact List.forall_mem_cons
  | top =>
    cases pol with
    | false => exact (and_iff_right (show against false y .top from .top y)).symm
    | true => exact List.forall_mem_cons
  | _ => cases pol <;> exact List.forall_mem_cons

private theorem front_against (pol : Bool) (xs : List T) (y : T) :
    (∀ z ∈ front pol xs, against pol y z) ↔ ∀ x ∈ xs, against pol y x := by
  unfold front
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, acc_against, ih, List.forall_mem_cons]

theorem front_left (xs : List T) (b : T) :
    (∀ a ∈ front true xs, Subtype a b) ↔ ∀ a ∈ xs, Subtype a b :=
  front_against true xs b

theorem front_right (ys : List T) (a : T) :
    (∀ b ∈ front false ys, Subtype a b) ↔ ∀ b ∈ ys, Subtype a b :=
  front_against false ys a

theorem cross_front (xs ys : List T) :
    Cross (front true xs) (front false ys) ↔ Cross xs ys := by
  constructor
  · intro h a ha b hb
    exact (front_left xs b).mp (fun z hz => (front_right ys z).mp (h z hz) b hb) a ha
  · intro h a ha
    exact (front_right ys a).mpr fun b hb =>
      (front_left xs b).mpr (fun z hz => h z hz b hb) a ha

theorem frontAcc_le (pol : Bool) (t : T) (tail : List T) :
    weight (frontAcc pol t tail) ≤ nodes t + weight tail := by
  induction t generalizing tail with
  | union a b l r | inter a b l r =>
    have := l (frontAcc pol b tail)
    have := r tail
    cases pol <;> simp [frontAcc, weight_cons, nodes] <;> omega
  | _ => cases pol <;> simp [frontAcc, weight_cons]

theorem front_le (pol : Bool) (xs : List T) : weight (front pol xs) ≤ weight xs := by
  unfold front
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.foldr_cons, weight_cons]
    exact Nat.le_trans (frontAcc_le pol x _) (Nat.add_le_add_left ih _)

end Yulang.StructuralDecisions.Batch
