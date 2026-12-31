import Yulang.DemandBatch
import Yulang.DemandCircuit

/-!
# From positive constraint circuits to binary batches

Conjunction concatenates requirements. A disjunction of two blocks is
kept as one pair, even if both alternatives mention many shared slots.
Only a disjunction with a nested choice requires a case split.
-/

namespace Yulang.Demand.Circuit

open Inference (Comp)
open SignedStructural

variable {α : Type}

/-- An accumulator keeps the extraction of a block linear in its size. -/
def block : Circuit α → List α → Option (List α)
  | .yes, tail => some tail
  | .atom a, tail => some (a :: tail)
  | .both p q, tail => (q.block tail).bind p.block
  | _, _ => none

theorem block_iff {p : Circuit α} {tail xs : List α} (h : p.block tail = some xs)
    (R : α → Prop) : (∀ x ∈ xs, R x) ↔ p.Holds R ∧ ∀ x ∈ tail, R x := by
  induction p generalizing tail xs with
  | yes | atom => simp [block] at h; subst xs; simp [Holds]
  | no | either => simp [block] at h
  | both p q ip iq =>
    obtain ⟨ys, r, l⟩ := Option.bind_eq_some_iff.mp h
    rw [ip l, iq r, Holds, and_assoc]

def batches : Circuit α → Batch α → Search Bool (Batch α)
  | .yes, b => .ok b
  | .no, _ => .fail
  | .atom a, b => .ok (b.push a)
  | .both p q, b => (p.batches b).bind q.batches
  | .either p q, b =>
    match p.block [], q.block [] with
    | some x, some y => .ok (b.choose x y)
    | _, _ => .step fun side => if side then p.batches b else q.batches b

theorem batches_iff (p : Circuit α) (b : Batch α) (R : α → Prop) :
    (p.batches b).accept (Batch.Holds R) ↔ p.Holds R ∧ b.Holds R := by
  induction p generalizing b with
  | yes | no | atom => simp [batches, Search.accept, Holds, Batch.push_iff]
  | both p q ip iq =>
    rw [batches, Search.accept_bind, Holds, and_assoc, and_left_comm, ← ip, Search.accept_iff,
      Search.accept_iff (p.batches b) (Batch.Holds R)]
    simp only [iq, ← exists_and_left, and_left_comm]
  | either p q ip iq =>
    rw [batches, Holds]
    split
    · rename_i xs ys l r
      simp only [Search.accept, Batch.choose_iff, block_iff l, block_iff r,
        List.not_mem_nil, false_implies, implies_true, and_true]
    · simp [Search.accept, Bool.exists_bool, ip, iq, or_and_right, or_comm]

/-- No nested disjunction below any disjunction. -/
def binary : Circuit α → Prop
  | .both p q => p.binary ∧ q.binary
  | .either p q => (p.block []).isSome ∧ (q.block []).isSome
  | _ => True

theorem one_batch (p : Circuit α) (h : p.binary) (b : Batch α) :
    p.batches b = .fail ∨ ∃ z, p.batches b = .ok z := by
  induction p generalizing b with
  | yes | no | atom => simp [batches]
  | both p q ip iq =>
    rw [batches]
    rcases ip h.1 b with empty | ⟨z, one⟩
    · simp [empty, Search.bind]
    · rw [one, Search.bind]
      exact iq h.2 z
  | either p q =>
    obtain ⟨x, l⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨y, r⟩ := Option.isSome_iff_exists.mp h.2
    simp [batches, l, r]

def anyBatch (test : Batch α → Bool) : Search Bool (Batch α) → Bool
  | .fail => false
  | .ok b => test b
  | .step f => anyBatch test (f true) || anyBatch test (f false)

private theorem anyBatch_iff (test : Batch α → Bool) (p : Search Bool (Batch α)) :
    anyBatch test p = true ↔ p.accept (fun b => test b = true) := by
  induction p with
  | step f ih => simp [anyBatch, Search.accept, Bool.exists_bool, ih, or_comm]
  | _ => simp [anyBatch, Search.accept]

variable {d : Nat} {K ι : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound ι C

def solve (g : Flow ι) (p : Circuit B) := anyBatch (Batch.solve g) (p.batches {})

theorem solve_iff (g : Flow ι) (p : Circuit B) :
    p.solve g = true ↔ ∃ v, g.Respects v ∧ p.Holds (Bound.Holds v) := by
  rw [solve, anyBatch_iff, Search.accept_iff]
  have good (v : ι → C) : p.Holds (Bound.Holds v) ↔
      (p.batches {}).accept (Batch.Holds (Bound.Holds v)) := by
    simp [batches_iff, Batch.Holds]
  constructor
  · rintro ⟨b, path, ok⟩
    obtain ⟨v, flow, sat⟩ := (Batch.solve_iff ..).mp ok
    exact ⟨v, flow, (good v).mpr ((Search.accept_iff ..).mpr ⟨b, path, sat⟩)⟩
  · rintro ⟨v, flow, sat⟩
    obtain ⟨b, path, bs⟩ := (Search.accept_iff ..).mp ((good v).mp sat)
    exact ⟨b, path, (Batch.solve_iff ..).mpr ⟨v, flow, bs⟩⟩

end Yulang.Demand.Circuit
