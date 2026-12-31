import Yulang.OpenProject

/-!
# Symbolic jobs before choosing a value or a row

Each job is a complete set of obligations between two lists. Keep
variables as leaves. Matching outer constructors give independent
subjobs, with two additional row obligations at an arrow. A mismatch
in shape leaves an open block for the graph, never a rejection.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural

variable {m d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)
local notation "R" => RowTerm (Fin m)

structure Job (m : Nat) where
  left : List (TyTerm (Fin m))
  right : List (TyTerm (Fin m))

structure Rows (m : Nat) where
  left : List (RowTerm (Fin m))
  right : List (RowTerm (Fin m))

local notation "J" => Job m
local notation "W" => Rows m
local notation "V" => Fin m → Comp (model d K)

def Job.holds (ρ : V) (j : J) := Cross ρ j.left j.right
def Job.size (j : J) := weight j.left + weight j.right
def Job.visits (j : J) := OpenGraph.visits true j.left + OpenGraph.visits false j.right
def Job.width (j : J) := j.left.length + j.right.length
def Rows.holds (ρ : V) (w : W) := RowCross ρ w.left w.right
def Rows.width (w : W) := w.left.length + w.right.length

inductive Step (m : Nat) where
  | done
  | keep (j : Job m)
  | one (j : Job m)
  | two (p q : Job m)
  | arrow (input output : Rows m) (p q : Job m)

local notation "S" => Step m

def Step.holds (ρ : V) : S → Prop
  | .done => True
  | .keep j | .one j => j.holds ρ
  | .two p q => p.holds ρ ∧ q.holds ρ
  | .arrow u v p q => u.holds ρ ∧ v.holds ρ ∧ p.holds ρ ∧ q.holds ρ

def Step.children : S → Nat
  | .done | .keep _ => 0
  | .one j => j.size
  | .two p q | .arrow _ _ p q => p.size + q.size

/-- Reserve a bound and an exact comparison for each retained endpoint. -/
def Step.ports : S → Nat
  | .keep j => 2 * j.width
  | .arrow u v _ _ => u.width + v.width
  | _ => 0

def heads (j : J) : Shape m → Shape m → S
  | .pair ps, .pair qs =>
    .two ⟨ps.map Prod.fst, qs.map Prod.fst⟩ ⟨ps.map Prod.snd, qs.map Prod.snd⟩
  | .tag i xs, .tag k ys =>
    if i = k then .one ⟨xs, ys⟩ else .keep j
  | .arrow ps, .arrow qs =>
    .arrow ⟨qs.map fun z => z.2.1, ps.map fun z => z.2.1⟩
      ⟨ps.map fun z => z.2.2.2, qs.map fun z => z.2.2.2⟩
      ⟨qs.map Prod.fst, ps.map Prod.fst⟩
      ⟨ps.map fun z => z.2.2.1, qs.map fun z => z.2.2.1⟩
  | _, _ => .keep j

def step (j : J) : S :=
  let xs := front true j.left
  let ys := front false j.right
  if xs.isEmpty || ys.isEmpty then .done
  else match shape xs, shape ys with
    | some a, some b => heads ⟨xs, ys⟩ a b
    | _, _ => .keep ⟨xs, ys⟩

private theorem heads_exact (ρ : V) (a b : Shape m) :
    (heads ⟨a.unpack, b.unpack⟩ a b).holds ρ ↔ Cross ρ a.unpack b.unpack := by
  rw [heads.eq_def]
  split
  · exact (pair_cross ρ ..).symm
  · split
    · rename_i eq
      cases eq
      exact (tag_cross ρ ..).symm
    · exact Iff.rfl
  · exact (arrow_cross ρ ..).symm
  · exact Iff.rfl

theorem step_exact (ρ : V) (j : J) : (step j).holds ρ ↔ j.holds ρ := by
  unfold step Job.holds
  rw [← cross_front]
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h with h | h <;> simp [Step.holds, h, Cross]
  · split
    · rename_i a b ha hb
      rw [← shape_exact ha, ← shape_exact hb]
      exact heads_exact ρ _ _
    · exact Iff.rfl

end Yulang.OpenGraph
