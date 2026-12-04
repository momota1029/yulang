import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

/-- Proof-free computation of no internal double LF and no trailing LF,
with a separately checked induction back to the frozen scanner predicate. -/
def cleanBlockBool : List Char → Bool
  | [] => true
  | [x] => x != '\n'
  | x::y::ys => (x != '\n' || y != '\n') && cleanBlockBool (y::ys)

theorem cleanBlockBool_sound (xs : List Char) (h : cleanBlockBool xs = true) :
    CleanBlock622 xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => simpa [cleanBlockBool,CleanBlock622] using h
    | cons y ys =>
      simp only [cleanBlockBool,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
      exact ⟨h.1,ih h.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
