import Yulang.RegisterCalls

/-! Each iteration writes a new cell immediately after the retained
    prefix and extends the visible prefix only on a true bit. -/
namespace RowPrefix
variable {α : Type}

def write (live : List α) (p : Bool × α) : List α :=
  (live ++ [p.2]).take (live.length + p.1.toNat)

theorem step (live : List α) (p : Bool × α) :
    write live p = if p.1 then live ++ [p.2] else live := by
  obtain ⟨keep, v⟩ := p
  cases keep <;> simp [write]
  exact List.take_of_length_le (by simp)

theorem output (live : List α) (xs : List (Bool × α)) :
    xs.foldl write live = live ++ (xs.filter Prod.fst).map Prod.snd := by
  have h : @write α = fun l p => if p.1 then l ++ [p.2] else l := by
    funext l p
    exact step l p
  rw [h]
  exact Yulang.RegisterCalls.append_selected xs Prod.fst Prod.snd live

theorem capacity (live : List α) (xs : List (Bool × α)) :
    (xs.foldl write live).length ≤ live.length + xs.length := by
  rw [output, List.length_append, List.length_map]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem blocks (live : List α) (xs ys : List (Bool × α)) :
    (xs ++ ys).foldl write live =
      (live ++ (xs.filter Prod.fst).map Prod.snd) ++ (ys.filter Prod.fst).map Prod.snd := by
  rw [List.foldl_append, output, output]

/-- Given ordered positions and a padding of arbitrary words, the
    number of selected positions suffices to expose the correct prefix. -/
theorem permutation (live : List α) (positions : List ι)
    (keep : ι → Bool) (word : ι → α) (padding : List α) :
    let order := positions.filter keep
    live ++ (order.map word ++ padding).take order.length =
      (positions.map fun i => (keep i, word i)).foldl write live := by
  dsimp only
  rw [output]
  have crop (l : List ι) :
      (l.map word ++ padding).take l.length = l.map word := by
    simpa only [List.length_map] using @List.take_left α (l.map word) padding
  rw [crop]
  congr 1
  induction positions with
  | nil => rfl
  | cons i is ih => cases h : keep i <;> simp [h, ih]

#print axioms permutation
#print axioms step
#print axioms output
#print axioms capacity
#print axioms blocks
end RowPrefix
