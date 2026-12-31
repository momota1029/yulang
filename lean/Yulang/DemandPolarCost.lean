import Yulang.StructuralFocus
import Yulang.StructuralFieldSize
import Yulang.DemandDagPolar

/-!
# Product bound for polar ground comparisons

A scan can compare both sides of a producer union with one consumer.
Dually a consumer intersection can reuse the producer. At a record,
charge each requested label against its first visible target field.
These charges count visits to scan and calls to general rule search.
They exclude label lookup, row checks, and the cost of type equality.
-/
namespace Yulang.StructuralDecisions.Focus

open SignedStructural Demand.Interface.Dag

variable {d n m : Nat} {K : Type}
local notation "T" => Ty d K

private def Paid (c : Count) (n : Nat) : Prop := c.calls ≤ n ∧ c.searches = 0

private theorem free (b : Bool) (n : Nat) : Paid (counted.leaf b) n :=
  ⟨Nat.zero_le _, rfl⟩

private theorem Paid.weaken {c : Count} (h : Paid c n) (bound : n ≤ m) : Paid c m :=
  ⟨Nat.le_trans h.1 bound, h.2⟩

private theorem Paid.visit {c : Count} (h : Paid c n) (bound : n + 1 ≤ m) :
    Paid (counted.observe c) m :=
  ⟨Nat.le_trans (Nat.succ_le_succ h.1) bound, h.2⟩

private theorem Paid.both {x y : Count}
    (hx : Paid x n) (hy : Paid y m) : Paid (counted.both x (fun _ => y)) (n + m) := by
  dsimp only [counted]
  split
  · exact ⟨Nat.add_le_add hx.1 hy.1, by simp only [hx.2, hy.2, Nat.zero_add]⟩
  · exact hx.weaken (Nat.le_add_right ..)

private theorem paid_every (f : Nat → Count) (w : Nat → Nat) (n : Nat)
    (each : ∀ i, Paid (f i) (n * w i)) (ls : List Nat) :
    Paid (every counted f ls) (n * (ls.map w).sum) := by
  induction ls with
  | nil => exact free _ _
  | cons i ls ih =>
    rw [every, List.map_cons, List.sum_cons, Nat.mul_add]
    exact (each i).both ih

private theorem positive (t : T) : 1 ≤ nodes t := by
  cases t <;> simp only [nodes] <;> omega

private theorem paid_leaf (a b : T) (value : Bool) :
    Paid (counted.observe (counted.leaf value)) (nodes a * nodes b) :=
  (free value 0).visit (Nat.mul_pos (positive a) (positive b))

private theorem field_polar {sign : Bool} {t u : T} {i : Nat} (h : Polar sign t)
    (get : t.lookup i = some u) : Polar sign u := by
  induction t with
  | record l v r _ ih =>
    rw [StructuralBase.Ty.lookup] at get
    split at get
    · cases get
      exact h.1
    · exact ih h.2 get
  | _ => simp [StructuralBase.Ty.lookup] at get

private theorem not_mixed {a b : T} (p : Polar true a) (q : Polar false b) :
    mixed a b = false := by
  unfold mixed
  split
  · exact False.elim (Bool.false_ne_true p.1.symm)
  · exact False.elim (Bool.false_ne_true q.1)
  · rfl

variable [DecidableEq K]

private theorem scan_paid (n : Nat) (a b : T) (bound : nodes a + nodes b ≤ n)
    (p : Polar true a) (q : Polar false b) :
    Paid (scan counted a b) (nodes a * nodes b) := by
  induction n generalizing a b with
  | zero => have := positive a; omega
  | succ n ih =>
    rw [scan.eq_def]
    split
    · exact paid_leaf _ _ _
    rename_i ne
    split
    · exact paid_leaf _ _ _
    · exact paid_leaf _ _ _
    · rename_i x y _
      rw [nodes] at bound
      have l := ih x b (by omega) p.2.1 q
      have r := ih y b (by omega) p.2.2 q
      apply (l.both r).visit
      simp only [nodes, Nat.add_mul, Nat.one_mul]
      have := positive b
      omega
    · rename_i x y _ _
      rw [nodes] at bound
      have l := ih a x (by omega) p q.2.1
      have r := ih a y (by omega) p q.2.2
      apply (l.both r).visit
      simp only [nodes, Nat.mul_add, Nat.mul_one]
      have := positive a
      omega
    · rename_i x y z w
      simp only [nodes] at bound
      have l := ih x z (by omega) p.1 q.1
      have r := ih y w (by omega) p.2 q.2
      apply (l.both r).visit
      simp only [nodes, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    · rename_i i x j y
      split
      · simp only [nodes] at bound
        apply (ih x y (by omega) p q).visit
        simp only [nodes, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      · exact paid_leaf _ _ _
    · rename_i x _ y _ z _ w _
      simp only [nodes] at bound
      have l := ih z x (by omega) q.1 p.1
      have r := ih y w (by omega) p.2 q.2
      split
      · apply (l.both (r.both (free _ 0))).visit
        rw [Nat.mul_comm (nodes z) (nodes x)]
        simp only [nodes, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      · apply (l.both (free _ 0)).visit
        rw [Nat.mul_comm (nodes z) (nodes x)]
        simp only [nodes, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    · split
      · rw [visible_empty]
        let weight := fun i => ((b.lookup i).map nodes).getD 0
        let ls := (labels b).eraseDups
        refine Paid.visit (n := nodes a * (ls.map weight).sum) ?_ ?_
        · apply paid_every
          intro i
          split
          · rename_i u v ha hb
            have fa := field_lookup _ _ _ ha
            have fb := field_lookup _ _ _ hb
            have su := u.property
            have sv := v.property
            have sub := ih u.val v.val (by omega) (field_polar p fa) (field_polar q fb)
            apply sub.weaken
            simp only [weight, fb, Option.map_some, Option.getD_some]
            exact Nat.mul_le_mul_right _ (Nat.le_of_lt su)
          · exact free _ _
        · have fields : 1 + (ls.map weight).sum ≤ nodes b :=
            fields_size b ls (labels_unique b)
          have budget := Nat.mul_le_mul_left (nodes a) fields
          rw [Nat.mul_add, Nat.mul_one] at budget
          have := positive a
          omega
      · rw [not_mixed p q, ite_eq_right Bool.false_ne_true]
        exact paid_leaf _ _ _

theorem scan_bound (a b : T) (p : Polar true a) (q : Polar false b) :
    (scan counted a b).calls ≤ nodes a * nodes b ∧ (scan counted a b).searches = 0 :=
  scan_paid _ a b (Nat.le_refl _) p q

end Yulang.StructuralDecisions.Focus
