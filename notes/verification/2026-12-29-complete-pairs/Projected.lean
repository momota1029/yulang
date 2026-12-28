import Yulang.RegisterCalls

/-! Project two immutable columns with one total predicate. -/
namespace SelectedPair
variable {ι α β : Type}

theorem one (indices : List ι) (keep : ι → Bool) (value : ι → α)
    (initial : List ι) :
    indices.foldl (fun acc i => if keep i then acc ++ [value i] else acc)
      (initial.map value) = (initial ++ indices.filter keep).map value := by
  rw [Yulang.RegisterCalls.append_selected indices keep value, List.map_append]

theorem both (indices : List ι) (keep : ι → Bool)
    (x : ι → α) (y : ι → β) (initial : List ι) :
    let active := initial ++ indices.filter keep
    (indices.foldl (fun acc i => if keep i then acc ++ [x i] else acc) (initial.map x),
     indices.foldl (fun acc i => if keep i then acc ++ [y i] else acc) (initial.map y)) =
    (active.map x, active.map y) := by
  dsimp only
  rw [one, one]

#print axioms one
#print axioms both
end SelectedPair
