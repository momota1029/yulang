import Std

/-! Row alignment and feature products after complete-case filtering.
Functions of the same row index model the source columns. Parsing,
validating headers, learning the coding and choosing rows are separate. -/
namespace Yulang.Statistics.ModelData

variable {ι α β : Type}

theorem sameRows (rows : List ι) (x : ι → α) (y : ι → β) :
    (rows.map x).zip (rows.map y) = rows.map (fun i => (x i, y i)) := by
  induction rows with
  | nil => rfl
  | cons i rows ih => simp [ih]

theorem reuse (rows : List ι) (x : ι → α) (coding : α → β) :
    (rows.map x).map coding = rows.map (fun i => coding (x i)) := by
  simp [Function.comp_def]

theorem complete (rows : List ι) (x y : ι → Bool) :
    (rows.filter x).filter y = rows.filter (fun i => x i && y i) := by
  simp [List.filter_filter, Bool.and_comm]

theorem appendWidth (x products : List α) :
    (x ++ products).length = x.length + products.length := by simp

theorem blockSize (left right : List α) :
    (right.flatMap fun v => left.map fun u => (u,v)).length =
      right.length * left.length := by
  induction right with
  | nil => simp
  | cons v right ih => simp [ih, Nat.add_mul, Nat.add_comm]

variable {K : Type} [Lean.Grind.CommRing K]

theorem slope (b₀ b₁ b₂ b₃ x level : K) :
    b₀+b₁*x+b₂*level+b₃*(x*level) = (b₀+b₂*level)+(b₁+b₃*level)*x := by grind

end Yulang.Statistics.ModelData
