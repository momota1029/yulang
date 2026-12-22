import Std

/-! Pairwise deletion keeps source order. The same retained rows supply
both inputs, including the inputs to the two ranking operations. -/
namespace Yulang.Statistics.Pairs

variable {ι α β : Type}

def common (rows : List ι) (left right : ι → Bool) : List ι :=
  rows.filter fun i => left i && right i

theorem shared (rows : List ι) (left right : ι → Bool) :
    common rows left right = (rows.filter left).filter right := by
  simp [common, List.filter_filter, Bool.and_comm]

theorem symmetric (rows : List ι) (left right : ι → Bool) :
    common rows left right = common rows right left := by
  simp [common, Bool.and_comm]

theorem diagonal (rows : List ι) (keep : ι → Bool) :
    common rows keep keep = rows.filter keep := by
  simp [common]

theorem aligned (rows : List ι) (left right : ι → Bool) (x : ι → α) (y : ι → β) :
    let ids := common rows left right
    (ids.map x).zip (ids.map y) = ids.map (fun i => (x i, y i)) := by
  dsimp
  induction common rows left right with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem hidden (rows : List ι) (left right : ι → Bool) (x y : ι → α)
    (agree : ∀ i, left i = true → x i = y i) :
    (common rows left right).map x = (common rows left right).map y := by
  apply List.map_congr_left
  intro i h
  exact agree i (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1

-- When the statistic is symmetric on its two lists, reflecting the
-- stored triangle preserves the result even for tied or absent values.
theorem reflect (rows : List ι) (left right : ι → Bool) (x y : ι → α)
    (stat : List α → List α → Option β) (symm : ∀ a b, stat a b = stat b a) :
    stat ((common rows left right).map x) ((common rows left right).map y) =
    stat ((common rows right left).map y) ((common rows right left).map x) := by
  rw [symmetric rows left right, symm]

end Yulang.Statistics.Pairs
