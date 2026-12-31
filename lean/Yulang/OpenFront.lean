import Yulang.TypeConstraintGraph
import Yulang.SignedStructural

/-!
# Exposing the forced heads of an open comparison

Split a producer union or a consumer intersection before looking up
any variable. Every other nontrivial head, including a variable, stays
opaque. The same transformed lists work for every valuation.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural
open TypeSimplification (nodes)

variable {m d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)

def value (ρ : Fin m → Comp (model d K)) (t : T) : Ty d K := t.eval (model d K) ρ

def Cross (ρ : Fin m → Comp (model d K)) (xs ys : List T) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ ys, Subtype (value ρ a) (value ρ b)

def weight (xs : List T) : Nat := (xs.map nodes).sum

theorem weight_cons (x : T) (xs : List T) : weight (x :: xs) = nodes x + weight xs := by
  simp [weight]

theorem length_le_weight (xs : List T) : xs.length ≤ weight xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have pos : 0 < nodes x := by cases x <;> simp only [nodes] <;> omega
    rw [List.length_cons, weight_cons]
    omega

def frontAcc (pol : Bool) (t : T) (tail : List T) : List T :=
  match pol, t with
  | true, .union x y | false, .inter x y => frontAcc pol x (frontAcc pol y tail)
  | true, .bottom | false, .top => tail
  | _, _ => t :: tail

def front (pol : Bool) (xs : List T) : List T := xs.foldr (frontAcc pol) []

section
variable (ρ : Fin m → Comp (model d K))

private def against (pol : Bool) (y x : T) : Prop :=
  if pol then Subtype (value ρ x) (value ρ y) else Subtype (value ρ y) (value ρ x)

private theorem acc_against (pol : Bool) (x y : T) (tail : List T) :
    (∀ z ∈ frontAcc pol x tail, against ρ pol y z) ↔
      against ρ pol y x ∧ ∀ z ∈ tail, against ρ pol y z := by
  induction x generalizing tail with
  | union a b l r =>
    cases pol with
    | true =>
      rw [frontAcc, l, r, ← and_assoc]
      exact and_congr (StructuralBase.union_is_join (value ρ a) (value ρ b) (value ρ y)).symm
        Iff.rfl
    | false => exact List.forall_mem_cons
  | inter a b l r =>
    cases pol with
    | false =>
      rw [frontAcc, l, r, ← and_assoc]
      exact and_congr (StructuralBase.inter_is_meet (value ρ a) (value ρ b) (value ρ y)).symm
        Iff.rfl
    | true => exact List.forall_mem_cons
  | bottom =>
    cases pol with
    | true => exact (and_iff_right (show against ρ true y .bottom from .bottom _)).symm
    | false => exact List.forall_mem_cons
  | top =>
    cases pol with
    | false => exact (and_iff_right (show against ρ false y .top from .top _)).symm
    | true => exact List.forall_mem_cons
  | _ => cases pol <;> exact List.forall_mem_cons

private theorem front_against (pol : Bool) (xs : List T) (y : T) :
    (∀ z ∈ front pol xs, against ρ pol y z) ↔ ∀ x ∈ xs, against ρ pol y x := by
  unfold front
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, acc_against, ih, List.forall_mem_cons]

theorem front_left (xs : List T) (b : T) :
    (∀ a ∈ front true xs, Subtype (value ρ a) (value ρ b)) ↔
    ∀ a ∈ xs, Subtype (value ρ a) (value ρ b) := front_against ρ true xs b

theorem front_right (ys : List T) (a : T) :
    (∀ b ∈ front false ys, Subtype (value ρ a) (value ρ b)) ↔
    ∀ b ∈ ys, Subtype (value ρ a) (value ρ b) := front_against ρ false ys a

theorem cross_front (xs ys : List T) :
    Cross ρ (front true xs) (front false ys) ↔ Cross ρ xs ys := by
  constructor
  · intro h a ha b hb
    exact (front_left ρ xs b).mp (fun z hz => (front_right ρ ys z).mp (h z hz) b hb) a ha
  · intro h a ha
    exact (front_right ρ ys a).mpr fun b hb =>
      (front_left ρ xs b).mpr (fun z hz => h z hz b hb) a ha

end

/-- Number of calls to the accumulator, including dropped heads. -/
def exposed (pol : Bool) : T → Nat
  | .union x y => if pol then 1 + exposed pol x + exposed pol y else 1
  | .inter x y => if pol then 1 else 1 + exposed pol x + exposed pol y
  | _ => 1

def visits (pol : Bool) (xs : List T) := (xs.map (exposed pol)).sum

private theorem accounting (pol : Bool) (t : T) (xs : List T) :
    exposed pol t + weight (frontAcc pol t xs) + xs.length =
      nodes t + weight xs + (frontAcc pol t xs).length := by
  induction t generalizing xs with
  | union a b l r | inter a b l r =>
    have := l (frontAcc pol b xs)
    have := r xs
    cases pol <;> simp [exposed, frontAcc, nodes, weight_cons] <;> omega
  | _ => cases pol <;> simp [exposed, frontAcc, nodes, weight_cons] <;> omega

theorem visits_exact (pol : Bool) (xs : List T) :
    visits pol xs + weight (front pol xs) = weight xs + (front pol xs).length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have h := accounting pol t (front pol xs)
    change exposed pol t + visits pol xs + weight (frontAcc pol t (front pol xs)) =
      weight (t :: xs) + (frontAcc pol t (front pol xs)).length
    rw [weight_cons]
    omega

theorem nonzero (pol : Bool) (xs : List T) (h : front pol xs ≠ []) : 0 < visits pol xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons t xs =>
    have : 0 < exposed pol t := by
      cases t <;> cases pol <;> simp [exposed] <;> omega
    change 0 < exposed pol t + visits pol xs
    omega

end Yulang.OpenGraph
