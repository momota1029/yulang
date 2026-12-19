/-! A line has a finite budget even if some stretches have no upper bound.
Groups are listed from highest priority to lowest. This kernel specifies how
much each group can receive, independently of rounding within a group. -/
namespace Yulang.Glue

def take (room : Nat) (cap : Option Nat) : Nat :=
  min room (cap.getD room)

def used : List (Option Nat) → Nat → Nat
  | [], _ => 0
  | cap :: rest, room =>
    let n := take room cap
    n + used rest (room - n)

theorem bounded (caps : List (Option Nat)) (room : Nat) : used caps room ≤ room := by
  induction caps generalizing room with
  | nil => simp [used]
  | cons cap rest ih =>
    have h : take room cap ≤ room := Nat.min_le_left ..
    have := ih (room - take room cap)
    simp only [used]
    omega

theorem saturated (room : Nat) (cap : Option Nat) (rest : List (Option Nat))
    (lower : 0 < used rest (room - take room cap)) : cap = some (take room cap) := by
  have := bounded rest (room - take room cap)
  cases cap <;> simp [take] at * <;> omega

/-- A single unbounded fill after fixed content and a minimum gap. -/
theorem flush (body gap mark room : Nat) (fits : body + gap + mark ≤ room) :
    body + gap + take (room - (body + gap + mark)) none + mark = room := by
  simp [take]
  omega

end Yulang.Glue
