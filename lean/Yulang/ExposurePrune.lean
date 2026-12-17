import Yulang.ExposureCost

/-!
# Prune a mode with no possible observations

When the product bound map is empty, following the ancestry of a leaf
cannot introduce any position. The model of the optimized adjacency
uses an empty list of children in place of that one outgoing edge.
The implementation tests a single flag. No layout is copied.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Sparse

/-- A sufficient condition for skipping *all* predecessor requests.
It says nothing about how many predecessor links the graph contains. -/
def Empty (g : Layout) := ∀ i, (read g i).bounds = []

private def trim (p : Port) : Port :=
  if p.shape = .atom then { p with shape := .product [] [] } else p

def layout (g : Layout) (skip : Bool) := if skip then g.map trim else g

@[simp] theorem size (g : Layout) (skip : Bool) : (layout g skip).size = g.size := by
  cases skip <;> simp [layout]

private theorem read_trim (g : Layout) {i : Nat} (h : i < g.size) :
    read (layout g true) i = trim (read g i) := by simp [layout,read,h]

private theorem trimmed (g : Layout) (i : Nat) :
    (read (layout g true) i).bounds = (read g i).bounds := by
  by_cases h : i < g.size
  · rw [read_trim g h]
    unfold trim
    split <;> rfl
  · simp [read,layout,h]

theorem edges (g : Layout) (skip : Bool) (safe : skip = true → Empty g) :
    Edge (layout g skip) = Edge g := by
  cases skip with
  | false => rfl
  | true =>
    have no : ∀ i, (read g i).bounds = [] := safe rfl
    funext x y
    by_cases h : x.1 < g.size
    · simp only [Edge,size,trimmed,no,List.not_mem_nil,and_false,exists_false,or_false]
      rw [read_trim g h]
      unfold trim
      split
      · rename_i ha
        simp [ha,direct]
      · rfl
    · simp [Edge,h]

def startAt (g : Layout) : Site → Bool
  | .inspect (i,b) => b && (read g i).shape == .atom
  | .follow _ => false

/-- Rust elides just the from-root action. The predecessor instruction
itself retains its definition, although it can never be reached. -/
theorem adjacent (g : Layout) (skip : Bool) (s : Site) (h : index s < g.size) :
    work (layout g skip) s = if skip && startAt g s then [] else work g s := by
  cases skip with
  | false => simp [layout]
  | true =>
    rcases s with x|i <;> simp only [index] at h
    · rw [work,read_trim g h,work]
      unfold trim
      by_cases eq : (read g x.1).shape = .atom
      · cases x with
        | mk j b => cases b <;> simp [eq,direct,startAt]
      · simp [eq,startAt]
    · rw [work,read_trim g h,work]
      simp only [startAt]
      unfold trim
      split <;> simp

theorem valid {g : Layout} (ok : Valid g) (skip : Bool) : Valid (layout g skip) := by
  intro s t lt step
  rw [size] at lt ⊢
  rw [adjacent g skip s lt] at step
  split at step
  · contradiction
  · exact ok lt step

theorem width_le (g : Layout) (skip : Bool) : entries (layout g skip) ≤ entries g := by
  cases skip with
  | false => exact Nat.le_refl _
  | true =>
    simp only [layout,ite_true,entries,Array.toList_map,List.map_map]
    induction g.toList with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by
        simp only [Function.comp_apply,trim]
        split
        · rename_i h
          simp [width,fields,h]
        · exact Nat.le_refl _) ih

end Yulang.UnifiedInference.SccProjection.Exposure.Sparse
