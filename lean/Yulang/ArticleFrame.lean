import Yulang.BoxPlacement

/-!
# Japanese article frames

A full page of ordinary text determines the reference rectangle. Each
boundary in an actual column may require more than one standard advance.
The statements use integral layout units. Font measurement and rounding
at the document boundary are checked on actual output separately.
-/
namespace Yulang.ArticleFrame

open BoxPlacement (Fits span span_minimal)

/-- A requested near margin fixes the opposite margin. With no request
the two margins differ by at most one unit. -/
def margins (sheet measure : Nat) (near : Option Nat) : Option (Nat × Nat) :=
  let a := near.getD ((sheet - measure) / 2)
  if a + measure ≤ sheet then some (a, sheet - (a + measure)) else none

theorem margins_iff {sheet measure a b : Nat} {near : Option Nat} :
    margins sheet measure near = some (a,b) ↔
      a + measure + b = sheet ∧
      match near with
      | some n => a = n
      | none => a ≤ b ∧ b ≤ a + 1 := by
  cases near <;> simp only [margins,Option.getD] <;>
    split <;> simp <;> omega

/-- The column origin advances by its width and the inner gap, leaving
the full-width opening flush with the far edge of the second column. -/
theorem columns (left chars em gap : Nat) :
    let w := chars * em
    let whole := 2 * w + gap
    let right := left + w + gap
    right + w = left + whole ∧ right - (left + w) = gap := by
  dsimp
  omega

/-- N + 1 text lines have N intervals. The bottom of the last line
is part of the measure, not another baseline skip. -/
def height (em step intervals : Nat) := em + intervals * step

theorem ordinary (up down step gap n : Nat) (room : down + gap + up ≤ step) :
    up + span step gap (List.replicate n (down,up)) + down =
      height (up + down) step n := by
  induction n with
  | zero => simp [span,height]
  | succ n ih =>
    rw [List.replicate_succ,span,Nat.max_eq_left room]
    simp only [height,Nat.succ_mul] at *
    omega

theorem capacity (up down step gap n k : Nat) (room : down + gap + up ≤ step)
    (positive : 0 < step) :
    (∃ distance, Fits step gap (List.replicate k (down,up)) distance ∧
       up + distance + down ≤ height (up + down) step n) ↔ k ≤ n := by
  obtain ⟨exactFit,lower⟩ := span_minimal step gap (List.replicate k (down,up))
  have eq := ordinary up down step gap k room
  unfold height at *
  constructor
  · rintro ⟨d,h,lim⟩
    have bound := lower d h
    exact Nat.le_of_mul_le_mul_right (by omega) positive
  · intro h
    have le := Nat.mul_le_mul_right step h
    exact ⟨_,exactFit,by omega⟩

/-- Additional height (for example a fraction or a heading) cannot
create an extra line. If there are N intervals and one is taller than
the nominal step, no legal placement in this rectangle exists. -/
theorem actual (up down step gap n first last distance : Nat)
    (pairs : List (Nat × Nat)) (positive : 0 < step)
    (top : up ≤ first) (bottom : down ≤ last) (fit : Fits step gap pairs distance)
    (lim : first + distance + last ≤ height (up + down) step n) :
    pairs.length ≤ n ∧ (pairs.length = n → first = up ∧ last = down ∧
      ∀ p ∈ pairs, p.1 + gap + p.2 ≤ step) := by
  have bound : pairs.length * step ≤ distance ∧
      (pairs.length * step = distance → ∀ p ∈ pairs, p.1 + gap + p.2 ≤ step) := by
    clear lim
    induction fit with
    | nil => simp
    | cons _ _ _ _ ih =>
      rw [List.length_cons,Nat.succ_mul]
      refine ⟨by omega,?_⟩
      intro tight p mem
      rcases List.mem_cons.mp mem with rfl|m
      · simp only
        omega
      · exact ih.2 (by omega) p m
  unfold height at lim
  refine ⟨Nat.le_of_mul_le_mul_right (by omega) positive,?_⟩
  intro count
  subst n
  exact ⟨by omega,by omega,bound.2 (by omega)⟩

/-- A full-width opener at a candidate line start saves half its advance.
Only the start moves in the cumulative table. If the same glyph is inside
a longer line the end is unchanged. A tight pair may already spend the
other half of the opener's advance. -/
theorem opening (origin advance tight rest room : Nat) (limit : tight ≤ advance / 2) :
    let cut := advance / 2
    let finish := origin + (advance - tight) + rest
    let painted := (advance - tight - cut) + rest
    origin + cut ≤ origin + (advance - tight) ∧
    finish - (origin + cut) = painted ∧
    (painted ≤ room ↔ finish ≤ origin + cut + room) ∧
    painted + cut = finish - origin := by
  dsimp
  omega

end Yulang.ArticleFrame
