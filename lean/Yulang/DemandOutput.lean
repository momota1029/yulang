import Yulang.DemandPorts

/-!
# Symbolic results of computations with open inputs

An output keeps value constructors and references to the argument slots.
Each use supplies a target. The test follows unions and intersections of
that target without distributing one over the other. All alternatives
refer to the same slot assignment, including repeated slots.
-/

namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural
open StructuralDecisions (Comparison checkSigned checkSigned_exact nodes)

inductive Output (ι : Type) (d : Nat) (K : Type) where
  | known (t : Ty d K)
  | slot (i : ι)
  | pair (p q : Output ι d K)
  | tag (l : Nat) (p : Output ι d K)
  | join (p q : Output ι d K)

namespace Output

variable {ι K α : Type} {d : Nat}
local notation "C" => Comp (model d K)
local notation "T" => Ty d K

def read (v : ι → C) : Output ι d K → T
  | .known a => a
  | .slot i => (v i).1
  | .pair p q => .pair (p.read v) (q.read v)
  | .tag l p => .variant l (p.read v)
  | .join p q => .union (p.read v) (q.read v)

/-- Delay both branches of an output join until the target needs them. -/
private def unlessTop (t : T) (k : Unit → Circuit α) : Circuit α :=
  match t with
  | .top => .yes
  | _ => k ()

/-- A product or tag below a union must choose a whole alternative.
A target intersection imposes both constraints on the same output. -/
private def descend (product : T → T → Circuit α) (tagged : Nat → T → Circuit α) :
    T → Circuit α
  | .top => .yes
  | .union x y => .disj (descend product tagged x) (descend product tagged y)
  | .inter x y => .conj (descend product tagged x) (descend product tagged y)
  | .pair x y => product x y
  | .variant j t => tagged j t
  | _ => .no

def test [DecidableEq K] : Output ι d K → T → Circuit (Test ι d K)
  | .known a, t => unlessTop t fun _ => if checkSigned a t then .yes else .no
  | .slot i, t => unlessTop t fun _ => .atom (.value i t)
  | .pair p q, t =>
    descend (fun a b => .conj (p.test a) (q.test b)) (fun _ _ => .no) t
  | .tag l p, t =>
    descend (fun _ _ => .no) (fun j a => if l = j then p.test a else .no) t
  | .join p q, t => unlessTop t fun _ => .conj (p.test t) (q.test t)

@[simp] theorem test_top [DecidableEq K] (p : Output ι d K) : p.test .top = .yes := by
  cases p <;> rfl

private theorem unlessTop_iff (R : α → Prop) (s t : T) (k : Unit → Circuit α)
    (h : (k ()).Holds R ↔ Subtype s t) :
    (unlessTop t k).Holds R ↔ Subtype s t := by
  cases t with
  | top => exact iff_of_true trivial (.top _)
  | _ => exact h

private theorem rowTrans {r s u : Directed.Row d K} (h : RowLe r s) (k : RowLe s u) :
    RowLe r u := fun o ho => k o (h o ho)

private theorem product_iff (R : α → Prop) (a b : T) (left right : T → Circuit α)
    (hl : ∀ x, (left x).Holds R ↔ Subtype a x)
    (hr : ∀ y, (right y).Holds R ↔ Subtype b y) (t : T) :
    (descend (fun x y => .conj (left x) (right y)) (fun _ _ => .no) t).Holds R ↔
      Subtype (.pair a b) t := by
  induction t with
  | top => exact iff_of_true trivial (.top _)
  | union x y hx hy =>
    rw [descend, Circuit.disj_iff, hx, hy]
    constructor
    · rintro (h | h)
      · exact .trans h (.unionLeft _ _)
      · exact .trans h (.unionRight _ _)
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | unionLeft h => exact .inl h.sound
      | unionRight h => exact .inr h.sound
      | record shape => cases shape
  | inter x y hx hy =>
    rw [descend, Circuit.conj_iff, hx, hy]
    exact (StructuralBase.inter_is_meet ..).symm
  | pair x y =>
    rw [descend, Circuit.conj_iff, hl, hr]
    constructor
    · exact fun ⟨l, r⟩ => .pair l r
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | refl => exact ⟨.refl _, .refl _⟩
      | pair l r => exact ⟨l.sound, r.sound⟩
      | record shape => cases shape
  | _ =>
    simp only [descend, Circuit.Holds, false_iff]
    intro h
    cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
    | record shape => cases shape

private theorem tagged_iff (R : α → Prop) (l : Nat) (a : T) (payload : T → Circuit α)
    (hp : ∀ x, (payload x).Holds R ↔ Subtype a x) (t : T) :
    (descend (fun _ _ => .no) (fun j x => if l = j then payload x else .no) t).Holds R ↔
      Subtype (.variant l a) t := by
  induction t with
  | top => exact iff_of_true trivial (.top _)
  | union x y hx hy =>
    rw [descend, Circuit.disj_iff, hx, hy]
    constructor
    · rintro (h | h)
      · exact .trans h (.unionLeft _ _)
      · exact .trans h (.unionRight _ _)
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | unionLeft h => exact .inl h.sound
      | unionRight h => exact .inr h.sound
      | record shape => cases shape
  | inter x y hx hy =>
    rw [descend, Circuit.conj_iff, hx, hy]
    exact (StructuralBase.inter_is_meet ..).symm
  | variant j x =>
    rw [descend]
    constructor
    · split
      · rename_i e
        subst j
        exact fun h => .variant ((hp x).mp h)
      · exact False.elim
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | refl => exact (ite_eq_left rfl).symm ▸ (hp _).mpr (.refl _)
      | variant body => exact (ite_eq_left rfl).symm ▸ (hp _).mpr body.sound
      | record shape => cases shape
  | _ =>
    simp only [descend, Circuit.Holds, false_iff]
    intro h
    cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
    | record shape => cases shape

theorem test_iff [DecidableEq K] (v : ι → C) (p : Output ι d K) (t : T) :
    (p.test t).Holds (Test.Holds v) ↔ Subtype (p.read v) t := by
  induction p generalizing t with
  | known a =>
    rw [test, read]
    apply unlessTop_iff
    rw [← checkSigned_exact]
    cases checkSigned a t <;> simp [Circuit.Holds]
  | slot i => exact unlessTop_iff _ _ _ _ Iff.rfl
  | pair p q hp hq =>
    rw [test, read]
    exact product_iff _ _ _ _ _ hp hq t
  | tag l p hp =>
    rw [test, read]
    exact tagged_iff _ _ _ _ hp t
  | join p q hp hq =>
    rw [test, read]
    apply unlessTop_iff
    rw [Circuit.conj_iff, hp, hq]
    exact (StructuralBase.union_is_join ..).symm


/-- How many tests can be imposed at a given target node. A product
splits the target into disjoint subtrees, while a join shares the
same target between both branches. Without joins this factor is one. -/
def width : Output ι d K → Nat
  | .known _ | .slot _ => 1
  | .pair p q => max p.width q.width
  | .tag _ p => p.width
  | .join p q => 1 + p.width + q.width

theorem width_pos (p : Output ι d K) : 1 ≤ p.width := by
  induction p <;> simp only [width] <;> omega

private theorem conj_le (p q : Circuit α) :
    (p.conj q).nodeCount ≤ 1 + p.nodeCount + q.nodeCount := by
  unfold Circuit.conj
  split <;> simp only [Circuit.nodeCount] <;> omega

private theorem disj_le (p q : Circuit α) :
    (p.disj q).nodeCount ≤ 1 + p.nodeCount + q.nodeCount := by
  unfold Circuit.disj
  split <;> simp only [Circuit.nodeCount] <;> omega

private theorem single_le (w : Nat) (pos : 1 ≤ w) (t : T) : 1 ≤ w * nodes t := by
  have ht : 1 ≤ nodes t := by cases t <;> simp only [nodes] <;> omega
  exact Nat.mul_le_mul pos ht

private theorem unlessTop_le (w : Nat) (pos : 1 ≤ w) (t : T) (k : Unit → Circuit α)
    (bound : (k ()).nodeCount ≤ w * nodes t) :
    (unlessTop t k).nodeCount ≤ w * nodes t := by
  cases t with
  | top => exact single_le w pos (.top : T)
  | _ => exact bound

private theorem split_le {w a b l r : Nat} (pos : 1 ≤ w)
    (left : l ≤ w * a) (right : r ≤ w * b) :
    1 + l + r ≤ w * (1 + a + b) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

private theorem descend_le (product : T → T → Circuit α) (tagged : Nat → T → Circuit α)
    (w : Nat) (pos : 1 ≤ w)
    (two : ∀ a b, (product a b).nodeCount ≤ w * (1 + nodes a + nodes b))
    (one : ∀ i a, (tagged i a).nodeCount ≤ w * (1 + nodes a)) (t : T) :
    (descend product tagged t).nodeCount ≤ w * nodes t := by
  induction t with
  | union _ _ hl hr => exact Nat.le_trans (disj_le ..) (split_le pos hl hr)
  | inter _ _ hl hr => exact Nat.le_trans (conj_le ..) (split_le pos hl hr)
  | pair a b => exact two a b
  | variant i a => exact one i a
  | _ => exact single_le _ pos _

/-- A product bound on the generated circuit, independent of the
number of alternatives in a distributive normal form of the target. -/
theorem test_size_le [DecidableEq K] (p : Output ι d K) (t : T) :
    (p.test t).nodeCount ≤ p.width * nodes t := by
  induction p generalizing t with
  | known a =>
    have pos := width_pos (.known a : Output ι d K)
    rw [test]
    apply unlessTop_le _ pos
    split <;> exact single_le _ pos t
  | slot i =>
    have pos := width_pos (.slot i : Output ι d K)
    rw [test]
    exact unlessTop_le _ pos _ _ (single_le _ pos t)
  | pair p q hp hq =>
    have pos := width_pos (.pair p q)
    rw [test]
    apply descend_le _ _ _ pos
    · intro a b
      refine Nat.le_trans (conj_le ..) (split_le pos ?_ ?_)
      · exact Nat.le_trans (hp a) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      · exact Nat.le_trans (hq b) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    · intro i a
      exact single_le _ pos (.variant i a)
  | tag l p hp =>
    have pos := width_pos (.tag l p)
    rw [test]
    apply descend_le _ _ _ pos
    · intro a b
      exact single_le _ pos (.pair a b)
    · intro i a
      split
      · exact Nat.le_trans (hp a) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · exact single_le _ pos (.variant i a)
  | join p q hp hq =>
    have pos := width_pos (.join p q)
    rw [test]
    apply unlessTop_le _ pos
    refine Nat.le_trans (conj_le ..) ?_
    rw [width, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hl := hp t
    have hr := hq t
    have ht : 1 ≤ nodes t := by cases t <;> simp only [nodes] <;> omega
    omega

/-- Number of symbolic join constructors, counting repeated occurrences. -/
def joins : Output ι d K → Nat
  | .known _ | .slot _ => 0
  | .pair p q => p.joins + q.joins
  | .tag _ p => p.joins
  | .join p q => 1 + p.joins + q.joins

theorem width_le (p : Output ι d K) : p.width ≤ 2 * p.joins + 1 := by
  induction p <;> simp only [width, joins] <;> omega

theorem test_atoms_le [DecidableEq K] (p : Output ι d K) (t : T) :
    2 * (p.test t).atomCount ≤ p.width * nodes t + 1 := by
  have leaves (q : Circuit (Test ι d K)) : 2 * q.atomCount ≤ q.nodeCount + 1 := by
    induction q <;> simp only [Circuit.nodeCount, Circuit.atomCount] <;> omega
  exact Nat.le_trans (leaves _) (Nat.add_le_add_right (test_size_le p t) 1)

end Output
end Yulang.Demand.Interface
