import Yulang.LineBreaking

/-! Positions in integer font units after shaping. A run is indivisible
for line breaking, with a separate run of spaces suppressed at line end.
The ink of a glyph may extend beyond its advance. -/
namespace Yulang.GlyphLayout
open LineBreaking

structure Run where
  body : List Nat
  spaces : List Nat
  hard : Bool

def Run.measure (r : Run) : Piece := ⟨r.body.sum,r.spaces.sum,r.hard⟩

/-- The actual advances emitted on a line, in reading order. -/
def emit : List Run → List Nat
  | [] => []
  | [r] => r.body
  | r :: s :: rest => r.body ++ r.spaces ++ emit (s :: rest)

private theorem trailing_le (xs : List Piece) :
    (xs.getLast?.map Piece.spaces).getD 0 ≤ (xs.map (fun x => x.body + x.spaces)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp [List.getLast?_cons] at ih ⊢
      omega

theorem measured (rs : List Run) : (emit rs).sum = Paragraph.width (rs.map Run.measure) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [emit, Paragraph.width, Run.measure]
    | cons s rest =>
      rw [emit, List.sum_append, List.sum_append, ih]
      have bound := trailing_le ((s :: rest).map Run.measure)
      simp [Paragraph.width, Run.measure, List.getLast?_cons] at bound ⊢
      omega

/-- All lines of a legal layout have enough advance width for the emitted glyphs. -/
def Fits (cap : Nat) (rs : List Run) : Nat → List Nat → Prop
  | _, [] => True
  | n, m :: rest =>
    (emit ((rs.drop (rs.length - n)).take (n - m))).sum ≤ cap ∧ Fits cap rs m rest

theorem fits {rs : List Run} {cap n cuts}
    (legal : (Paragraph.mk cap (rs.map Run.measure)).Legal n cuts) :
    Fits cap rs n cuts := by
  induction legal with
  | done => trivial
  | line _ ok _ ih =>
    refine ⟨?_, ih⟩
    rw [measured]
    simpa [Paragraph.segment, Paragraph.size, List.map_drop, List.map_take] using ok.1

theorem chosen_fits {rs : List Run} {cap cuts}
    (h : (Paragraph.mk cap (rs.map Run.measure)).solve = some cuts) :
    Fits cap rs rs.length cuts := by
  simpa [Paragraph.size] using fits ((Paragraph.optimal _).mp h).1

/-- Clip a link to the half-open range of each visible line. -/
def clip (a b l r : Nat) : Option (Nat × Nat) :=
  if max a l < min b r then some (max a l, min b r) else none

theorem hit_iff (a b l r i : Nat) :
    (∃ q ∈ clip a b l r, q.1 ≤ i ∧ i < q.2) ↔
      a ≤ i ∧ i < b ∧ l ≤ i ∧ i < r := by
  unfold clip
  split <;> simp <;> omega

end Yulang.GlyphLayout
