import Std

/-! §3, §3c and §4b. A checked integer column and the pure addition
    loop after dictionary resolution. A wide value never wraps, even
    if a later partial sum would fit again. -/
namespace Yulang.ColumnSum

def fits (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

instance (x : Int) : Decidable (fits x) := by unfold fits; infer_instance

def pack (x : Int) : Option Int64 := if fits x then some (.ofInt x) else none

theorem pack_eq {xs : List Int} {ws : List Int64} (h : xs.mapM pack = some ws) :
    ws.map Int64.toInt = xs := by
  induction xs generalizing ws with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    by_cases hx : fits x
    · rw [show pack x = some (Int64.ofInt x) from ite_eq_left hx] at h
      cases tail : xs.mapM pack with
      | none => simp [tail] at h
      | some rest =>
        simp [tail] at h
        simp only [← h, List.map_cons, ih tail, Int64.toInt_ofInt_of_le hx.1 hx.2]
    · rw [show pack x = none from ite_eq_right hx] at h
      simp at h

theorem replace_eq (ws : List Int64) (i : Nat) (x : Int64) :
    (ws.set i x).map Int64.toInt = (ws.map Int64.toInt).set i x.toInt :=
  List.map_set

/-- A checked last element suffices for materializing a contiguous view.
    The origin is the first visible value, after dropping any hidden prefix. -/
theorem range_set_eq (first x : Int64) (n i : Nat)
    (last : first.toInt + ↑(n - 1) < 2^63) :
    (((List.range n).map (fun (j : Nat) => Int64.ofInt (first.toInt + j))).set i x).map Int64.toInt =
      ((List.range n).map (fun (j : Nat) => first.toInt + j)).set i x.toInt := by
  rw [replace_eq, List.map_map]
  apply congrArg (fun ys : List Int => ys.set i x.toInt)
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  have lo := Int64.le_toInt first
  dsimp only [Function.comp_apply]
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

inductive Acc where
  | word (n : Int64)
  | wide (n : Int)

def value : Acc → Int
  | .word x => x.toInt
  | .wide x => x

def add : Acc → Int64 → Acc
  | .word x, y =>
    if fits (x.toInt + y.toInt) then .word (x + y)
    else .wide (x.toInt + y.toInt)
  | .wide x, y => .wide (x + y.toInt)

theorem add_eq (a : Acc) (x : Int64) : value (add a x) = value a + x.toInt := by
  cases a with
  | wide => rfl
  | word y =>
    rw [add]
    by_cases h : fits (y.toInt + x.toInt)
    · rw [ite_eq_left h, value, value, Int64.toInt_add]
      unfold fits at h
      exact Int.bmod_eq_of_le (by omega) (by omega)
    · rw [ite_eq_right h]; rfl

theorem sum_eq (a : Acc) (xs : List Int64) :
    value (xs.foldl add a) = (xs.map Int64.toInt).foldl (· + ·) (value a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, ih, add_eq]

-- Keep the accumulator across leaf boundaries, including for binary64.
-- This equality requires no associativity or identity law.
theorem chunks_eq {α β : Type} (step : β → α → β) (seed : β) (chunks : List (List α)) :
    chunks.foldl (fun s xs => xs.foldl step s) seed = chunks.flatten.foldl step seed :=
  List.foldl_flatten.symm

end Yulang.ColumnSum
