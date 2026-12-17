import Yulang.PageSlots

/-! Measurements before painting. All dimensions use integer units. -/
namespace Yulang.ColumnLayout

/-- In reading order, left and right columns share a physical page. -/
theorem same_page (p : Nat) : (2*p) / 2 = p ∧ (2*p+1) / 2 = p := by omega

/-- Rounding the available line width down never crosses the right edge.
At most one unit is lost when a pair is centered. -/
theorem width (body gutter : Nat) (fits : gutter ≤ body) :
    let col := (body - gutter) / 2
    col + gutter + col ≤ body ∧ body ≤ col + gutter + col + 1 := by
  dsimp
  omega

/-- The shared title band is charged once. Each column independently
reserves the notes of its own lines below its body. -/
theorem fit (height title left right notesL notesR : Nat) :
    title + max (left + notesL) (right + notesR) ≤ height ↔
      title ≤ height ∧
      (notesL ≤ height - title ∧ left ≤ height - title - notesL) ∧
      (notesR ≤ height - title ∧ right ≤ height - title - notesR) := by
  rw [← Yulang.PageSlots.disjoint_iff, ← Yulang.PageSlots.disjoint_iff]
  omega

/-- A pair of scripts needs at least the OpenType minimum gap between
the bottom of the superscript and the top of the subscript. -/
theorem paired_scripts (rise drop upperDepth lowerHeight gap : Nat) :
    let extra := upperDepth + lowerHeight + gap - (rise + drop)
    upperDepth + lowerHeight + gap ≤ rise + (drop + extra) ∧
      ∀ d, upperDepth + lowerHeight + gap ≤ rise + (drop + d) → extra ≤ d := by
  dsimp
  constructor
  · omega
  · intro d h
    omega

end Yulang.ColumnLayout
