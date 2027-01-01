import Yulang.MatchedCalls

/-!
A frame owns a half-open span of caller ports. Only the matched part of a
composed edge must stay in that span. Ordinary caller edges remain free to
connect different frames.
-/
namespace Yulang.FrameOffsets

open PathBounds MatchedPaths MatchedCalls

universe u
variable {C : Type u} {width : Nat} (base : C → Nat)

def Disjoint (width : Nat) : Prop :=
  ∀ c d, c ≠ d → base c + width ≤ base d ∨ base d + width ≤ base c

def enter (c : C) (x : Nat) (i : Fin width) := x = base c + i.val
def leave (c : C) (j : Fin width) (y : Nat) := y = base c + j.val

theorem offset_eq_iff (h : Disjoint base width) (c d : C) (i j : Fin width) :
    base c + i.val = base d + j.val ↔ c = d ∧ i = j := by
  constructor
  · intro eq
    have same : c = d := by
      apply Classical.byContradiction
      intro ne
      rcases h c d ne with left | right <;> omega
    subst d
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel eq)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable (internal : Fin width → Fin width → Prop)

theorem single_iff (h : Disjoint base width) (c d : C) (i j : Fin width) :
    (∃ e a b, enter base e (base c + i.val) a ∧ Path internal a b ∧
        leave base e b (base d + j.val)) ↔ c = d ∧ Path internal i j := by
  constructor
  · rintro ⟨e, a, b, start, inside, stop⟩
    obtain ⟨rfl, rfl⟩ := (offset_eq_iff base h c e i a).mp start
    obtain ⟨rfl, rfl⟩ := (offset_eq_iff base h d c j b).mp stop
    exact ⟨rfl, inside⟩
  · rintro ⟨rfl, path⟩
    exact ⟨c, i, j, rfl, path, rfl⟩

theorem composed_iff (ordinary : Nat → Nat → Prop) (h : Disjoint base width)
    (c d : C) (i j : Fin width) :
    composed ordinary internal (enter base) (leave base) (base c + i.val) (base d + j.val) ↔
      ordinary (base c + i.val) (base d + j.val) ∨ c = d ∧ Path internal i j :=
  or_congr_right (single_iff base internal h c d i j)

private theorem append {i j k : Fin width} (p : Path internal i j) (q : Path internal j k) :
    Path internal i k := by
  induction q with
  | nil => exact p
  | snoc _ e ih => exact .snoc ih e

/-- With no ordinary edges, even a sequence of matched calls stays in its span. -/
theorem path_iff (h : Disjoint base width) (c d : C) (i j : Fin width) :
    Path (Step (system (fun _ _ => False) internal (enter base) (leave base)))
      ([], .inl (base c + i.val)) ([], .inl (base d + j.val)) ↔
      c = d ∧ Path internal i j := by
  rw [MatchedCalls.path_iff]
  constructor
  · intro path
    suffices ∀ y, Path (composed (fun _ _ => False) internal (enter base) (leave base))
        (base c + i.val) y → ∃ k, y = base c + k.val ∧ Path internal i k by
      obtain ⟨k, eq, reached⟩ := this _ path
      obtain ⟨rfl, rfl⟩ := (offset_eq_iff base h d c j k).mp eq
      exact ⟨rfl, reached⟩
    intro y walk
    induction walk with
    | nil => exact ⟨i, rfl, .nil⟩
    | snoc _ hop ih =>
      obtain ⟨k, rfl, prev⟩ := ih
      rcases hop with impossible | ⟨e, a, b, start, inside, stop⟩
      · exact False.elim impossible
      obtain ⟨rfl, rfl⟩ := (offset_eq_iff base h c e k a).mp start
      exact ⟨b, stop, append internal prev inside⟩
  · intro same
    exact .snoc .nil (.inr ((single_iff base internal h c d i j).mpr same))

end Yulang.FrameOffsets
