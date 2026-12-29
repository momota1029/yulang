import Yulang.FieldInputs
import Yulang.SequenceUpdates

/-!
# Reads of captured sequence items (§4.3, §4b.1, §6.5)

A reader may inspect any snapshot. Its path need not mention all
fields of a supplied record. Each upper bound on a complete item
(including any declared constraint) continues to hold independently.

This uses valid indices, a resolved set of readers and the first-order
field semantics. Determining which reads and replacements can reach a
cell in a source program is a separate obligation.
-/
namespace Yulang.CapturedFields

open CaseValues FieldInputs
open SequenceUpdates (inputs snapshots Valid visible_iff)

variable {F : Type}

structure Read (F : Type) where
  path : List Step
  result : Ty F

def supplied (xs : List (Value F)) (edits : List (Nat × Value F)) : Ty F :=
  fun v => v ∈ inputs xs edits

def admits (see : Visible) (xs : List (Value F)) (edits : List (Nat × Value F))
    (cap : Ty F) (reads : List (Read F)) (item : Ty F) : Prop :=
  Ty.Le (supplied xs edits) item ∧ Ty.Le item cap ∧
    ∀ r ∈ reads, Ty.Le item (required see r.path r.result)

def safe (see : Visible) (xs : List (Value F)) (edits : List (Nat × Value F))
    (cap : Ty F) (reads : List (Read F)) : Prop :=
  ∀ ys ∈ snapshots xs edits, ∀ v ∈ ys, cap v ∧
    ∀ r ∈ reads, ∃ y, project see r.path v = some y ∧ r.result y

variable {xs : List (Value F)} {edits : List (Nat × Value F)}
  {cap : Ty F} {reads : List (Read F)} {see : Visible}

/-- Only actual sources contribute to the least item type. This
includes an overwritten value even if no final item has its shape. -/
theorem least (valid : Valid xs edits) :
    admits see xs edits cap reads (supplied xs edits) ↔ safe see xs edits cap reads := by
  constructor
  · rintro ⟨_, upper, uses⟩ ys hy v hv
    have source := (visible_iff xs edits valid v).mp ⟨ys, hy, hv⟩
    exact ⟨upper v source, fun r hr =>
      (project_iff ..).mp (uses r hr v source)⟩
  · intro h
    have every (v : Value F) (hv : supplied xs edits v) :
        cap v ∧ ∀ r ∈ reads, ∃ y, project see r.path v = some y ∧ r.result y := by
      obtain ⟨ys, hy, inRow⟩ := (visible_iff xs edits valid v).mpr hv
      exact h ys hy v inRow
    exact ⟨fun _ hv => hv, fun v hv => (every v hv).1,
      fun r hr v hv => (project_iff ..).mpr ((every v hv).2 r hr)⟩

theorem interval_iff (valid : Valid xs edits) :
    (∃ item, admits see xs edits cap reads item) ↔ safe see xs edits cap reads := by
  rw [← least valid]
  constructor
  · rintro ⟨item, lower, upper, uses⟩
    exact ⟨fun _ hv => hv, fun v hv => upper v (lower v hv),
      fun r hr v hv => uses r hr v (lower v hv)⟩
  · exact fun h => ⟨_, h⟩

/-- Adding any collection of reads cannot change the least solution
as long as there is still a solution. -/
theorem reopen (valid : Valid xs edits) (extra : List (Read F)) :
    (∃ item, admits see xs edits cap (reads ++ extra) item) ↔
    safe see xs edits cap reads ∧ safe see xs edits Ty.any extra := by
  rw [interval_iff valid]
  simp only [safe, List.forall_mem_append, Ty.any, true_and, forall_and, and_assoc]

/-- A single read is insufficient evidence for a new lower bound.
A synthetic record containing just the selected field can violate
a sibling's requirement even on a singleton immutable snapshot. -/
theorem sibling (see : Visible) (i j : Nat) (diff : i ≠ j) (v w : Value F) :
    let x := Value.record [(i, v), (j, w)]
    let cap := Ty.required j (Ty.exact w)
    let reads : List (Read F) := [⟨[⟨0, i, .read⟩], Ty.exact v⟩]
    admits see [x] [] cap reads (supplied [x] []) ∧
      ¬ ∃ item, admits see [x] [] cap reads item ∧ item (.record [(i, v)]) := by
  dsimp only
  constructor
  · apply (least (by simp [Valid])).mpr
    simp [safe, snapshots, project, select, Ty.exact, Ty.required, lookup, Ne.symm diff]
  · rintro ⟨_, ⟨_, upper, _⟩, wrong⟩
    have := upper _ wrong
    simp [Ty.required, lookup, Ne.symm diff] at this

end Yulang.CapturedFields
