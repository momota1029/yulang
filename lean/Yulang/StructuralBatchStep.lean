import Yulang.StructuralBatchHeads
import Yulang.StructuralBatchHomogeneous
import Yulang.StructuralBatchCross
import Yulang.StructuralBatchWeights

/-!
# Factoring a rectangular family of structural comparisons

A job requires every producer to satisfy every demand. The distributive
law here is over universal quantification and conjunction. It asserts
no distributive law for types in the reference lattice. The coordinates
of a pair can be checked independently, as can the two sides of an arrow.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "V" => Shape d K

structure Job (d : Nat) (K : Type u) where
  left : List (Ty d K)
  right : List (Ty d K)

local notation "J" => Job d K

def Job.holds (j : J) := Cross j.left j.right
def Job.size (j : J) := weight j.left + weight j.right

inductive Step (d : Nat) (K : Type u) where
  | stop (ans : Option Bool)
  | one (p : Job d K)
  | two (p q : Job d K)

local notation "S" => Step d K

def Step.Valid (P : Prop) : S → Prop
  | .stop none => True
  | .stop (some b) => b = true ↔ P
  | .one j => j.holds ↔ P
  | .two p q => p.holds ∧ q.holds ↔ P

def Step.children : S → Nat
  | .stop _ => 0
  | .one j => j.size
  | .two p q => p.size + q.size

private theorem base_eq (b c : Inference.Base) :
    Subtype (.base b : T) (.base c) ↔ b = c := by
  constructor
  · intro h
    cases Comparison.complete (leRow := @RowLe d K)
        (fun ab bc o mem => bc o (ab o mem)) h with
    | refl => rfl
    | record ha => cases ha
  · rintro rfl
    exact .refl _

variable [DecidableEq K]

def splitHeads : V → V → S
  | .base b _, .base c _ => .stop (some (decide (b = c)))
  | .pair ps, .pair qs =>
    .two ⟨ps.map Prod.fst, qs.map Prod.fst⟩ ⟨ps.map Prod.snd, qs.map Prod.snd⟩
  | .tag i xs, .tag j ys => if i = j then .one ⟨xs, ys⟩ else .stop none
  | .arrow ps, .arrow qs =>
    if rows (qs.map fun z => z.2.1) (ps.map fun z => z.2.1) &&
       rows (ps.map fun z => z.2.2.2) (qs.map fun z => z.2.2.2) then
      .two ⟨qs.map Prod.fst, ps.map Prod.fst⟩
        ⟨ps.map fun z => z.2.2.1, qs.map fun z => z.2.2.1⟩
    else .stop (some false)
  | _, _ => .stop none

def inspect (xs ys : List T) : S :=
  match shape xs, shape ys with
  | some a, some b => splitHeads a b
  | _, _ => .stop none

/-- Inspect the simple-head condition only when the classification failed. -/
def settle (xs ys : List T) : S → S
  | .stop none =>
    if xs.all (simple true) && ys.all (simple false) then .stop (some false) else .stop none
  | s => s

omit [DecidableEq K] in
theorem settle_children (xs ys : List T) (s : S) :
    (settle xs ys s).children = s.children := by
  rw [settle.eq_def]
  split
  · split <;> rfl
  · rfl

def step (j : J) : S :=
  let xs := front true j.left
  let ys := front false j.right
  if xs.isEmpty || ys.isEmpty then .stop (some true)
  else settle xs ys (inspect xs ys)

private theorem heads_valid (a b : V) (ha : a.unpack ≠ []) (hb : b.unpack ≠ []) :
    (splitHeads a b).Valid (Cross a.unpack b.unpack) := by
  rw [splitHeads.eq_def]
  split
  · rename_i b n c m
    cases n <;> cases m <;> try contradiction
    simp [Step.Valid, Cross, Shape.unpack, List.mem_replicate, base_eq]
  · exact (pair_cross ..).symm
  · split
    · rename_i eq
      cases eq
      exact (tag_cross ..).symm
    · trivial
  · rw [arrow_cross]
    split
    · rename_i ok
      have ⟨l, r⟩ := Bool.and_eq_true_iff.mp ok
      rw [and_iff_right l, and_iff_right r]
      exact Iff.rfl
    · rename_i bad
      exact iff_of_false Bool.false_ne_true (fun h => bad (Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩))
  · trivial

private theorem simple_decided {xs ys : List T} (left : xs ≠ []) (right : ys ≠ [])
    (l : xs.all (simple true) = true) (r : ys.all (simple false) = true)
    (h : Cross xs ys) : inspect xs ys ≠ .stop none := by
  obtain ⟨key, lp, rp⟩ := simple_cross left right l r h
  unfold inspect
  cases key with
  | base b =>
    obtain ⟨_, a⟩ := shape_of_base b left fun x hx => head_base.mp (lp x hx)
    obtain ⟨_, b⟩ := shape_of_base b right fun y hy => head_base.mp (rp y hy)
    rw [a,b]
    simp [splitHeads]
  | pair =>
    obtain ⟨_, a⟩ := shape_of_pair left fun x hx => head_pair.mp (lp x hx)
    obtain ⟨_, b⟩ := shape_of_pair right fun y hy => head_pair.mp (rp y hy)
    rw [a,b]
    simp [splitHeads]
  | tag i =>
    obtain ⟨_, a⟩ := shape_of_tag i left fun x hx => head_tag.mp (lp x hx)
    obtain ⟨_, b⟩ := shape_of_tag i right fun y hy => head_tag.mp (rp y hy)
    rw [a,b]
    simp [splitHeads]
  | arrow =>
    obtain ⟨_, a⟩ := shape_of_arrow left fun x hx => head_arrow.mp (lp x hx)
    obtain ⟨_, b⟩ := shape_of_arrow right fun y hy => head_arrow.mp (rp y hy)
    rw [a,b]
    simp only [splitHeads]
    split <;> simp

private theorem settled_valid (xs ys : List T) (left : xs ≠ []) (right : ys ≠ []) :
    (settle xs ys (inspect xs ys)).Valid (Cross xs ys) := by
  rw [settle.eq_def]
  split
  · rename_i miss
    split
    · rename_i good
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp good
      exact iff_of_false Bool.false_ne_true fun h => simple_decided left right l r h miss
    · trivial
  · unfold inspect
    split
    · rename_i a b ha hb
      rw [← shape_exact ha] at left ⊢
      rw [← shape_exact hb] at right ⊢
      exact heads_valid _ _ left right
    · trivial

theorem step_valid (j : J) : (step j).Valid j.holds := by
  unfold step Job.holds
  rw [← cross_front]
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h with h | h <;> simp [Step.Valid, h, Cross]
  · rename_i ne
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at ne
    exact settled_valid _ _ ne.1 ne.2

end Yulang.StructuralDecisions.Batch
