import Std

/-! Exact searches retain a bounded set per query. Keys include the
reference row to distinguish equal distances. The order is abstract; the
floating point metric and the array heap representation are separate. -/
namespace Yulang.BiocNeighbors

variable {A : Type} {precedes : A → A → Prop} {k : Nat}

def Best (precedes : A → A → Prop) (k : Nat) (kept discarded : List A) : Prop :=
  kept.length = k ∧ ∀ a ∈ kept, ∀ b ∈ discarded, precedes a b

theorem start (keys : List A) : Best precedes keys.length keys [] := by
  simp [Best]

theorem ignore_worse
    (chain : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    {kept discarded : List A} {worst incoming : A}
    (best : Best precedes k kept discarded)
    (bound : ∀ a ∈ kept, precedes a worst)
    (later : precedes worst incoming) :
    Best precedes k kept (incoming :: discarded) := by
  refine ⟨best.1, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact chain (bound a ha) later
  · exact best.2 a ha b h

theorem replace_worst
    (chain : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    {rest discarded : List A} {worst incoming : A}
    (best : Best precedes k (worst :: rest) discarded)
    (bound : ∀ a ∈ rest, precedes a worst)
    (earlier : precedes incoming worst) :
    Best precedes k (incoming :: rest) (worst :: discarded) := by
  refine ⟨by simpa using best.1, ?_⟩
  intro a ha b hb
  have le : precedes a worst := by
    rcases List.mem_cons.mp ha with rfl | h
    · exact earlier
    · exact bound a h
  rcases List.mem_cons.mp hb with rfl | h
  · exact le
  · exact chain le (best.2 worst (by simp) b h)

theorem reorder {kept sorted discarded : List A}
    (best : Best precedes k kept discarded) (perm : kept.Perm sorted) :
    Best precedes k sorted discarded := by
  exact ⟨perm.length_eq.symm.trans best.1,
    fun a ha => best.2 a (perm.mem_iff.mpr ha)⟩

-- Exclude a row by position, never by equality of its coordinates.
def inRange (skip : Option Nat) (within : Nat → Bool) (ids : List Nat) :=
  ids.filter (fun i => some i != skip && within i)

theorem range_membership (skip : Option Nat) (within : Nat → Bool)
    (ids : List Nat) (i : Nat) :
    i ∈ inRange skip within ids ↔ i ∈ ids ∧ some i ≠ skip ∧ within i := by
  simp [inRange]

-- Each result row keeps its query identity even when its ID list is
-- empty. Flat hit pairs preserve the order and multiplicities of IDs.
theorem hit_subjects (rows : List (Nat × List Nat)) :
    (rows.flatMap (fun row => row.2.map (fun j => (row.1,j)))).map Prod.snd =
    rows.flatMap Prod.snd := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [ih, Function.comp_def]

def reciprocalPairs (left : List Nat) (forward reverse : Nat → List Nat) :=
  left.flatMap fun i =>
    ((forward i).filter fun j => (reverse j).contains i).map fun j => (i, j)

theorem mutual_membership (left : List Nat) (forward reverse : Nat → List Nat)
    (i j : Nat) :
    (i,j) ∈ reciprocalPairs left forward reverse ↔ i ∈ left ∧ j ∈ forward i ∧ i ∈ reverse j := by
  simp [reciprocalPairs]

end Yulang.BiocNeighbors
