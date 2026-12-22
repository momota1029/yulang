import Std

/-!
The library resolves identifiers to positions before gathering data.
Here positions are already valid. The same ordered indices must reach
the annotations, every assay and each sample-wise reduction. No new
core rule is required. These are properties of list operations, not of
the string indexer, floating-point solver or its implementation in Rust.
-/
namespace Yulang.Bioc

variable {I J K A B C : Type}

def block (rows : List I) (cols : List J) (a : I → J → A) : List (List A) :=
  rows.map fun i => cols.map (a i)

theorem shape (rows : List I) (cols : List J) (a : I → J → A) :
    (block rows cols a).length = rows.length ∧
    ∀ row ∈ block rows cols a, row.length = cols.length := by
  constructor
  · simp [block]
  · intro row h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp

-- Includes empty selections and permutations. This also applies to
-- component extraction from a score matrix or a loading matrix.
theorem reindex (rs : List I) (cs : List J) (r : I → B) (c : J → C) (a : B → C → A) :
    block (rs.map r) (cs.map c) a = block rs cs (fun i j => a (r i) (c j)) := by
  simp [block, List.map_map, Function.comp_def]

-- Mapping a delayed source and then folding gives the same result as
-- consuming each requested block once. The nonempty case can specialize
-- the accumulator layout from the first result, before entering the loop.
def consume (keys : List I) (read : I → A) (step : B → A → B) (seed : B) : B :=
  match keys with
  | [] => seed
  | i :: rest => rest.foldl (fun acc j => step acc (read j)) (step seed (read i))

theorem foldBlocks (keys : List I) (read : I → A) (step : B → A → B) (seed : B) :
    consume keys read step seed = (keys.map read).foldl step seed := by
  cases keys with
  | nil => rfl
  | cons i rest =>
    simp only [consume, List.map_cons, List.foldl_cons, List.foldl_map]

theorem paired (ids : List I) (label : I → A) (value : I → B) :
    (ids.map label).zip (ids.map value) = ids.map (fun i => (label i, value i)) := by
  induction ids with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem assayRows (rs : List I) (cs : List J) (anno : I → B) (assay : I → J → A) :
    (rs.map anno).zip (block rs cs assay) =
    rs.map (fun i => (anno i, cs.map (assay i))) :=
  paired rs anno (fun i => cs.map (assay i))

-- Sample coordinates live on rows, whereas samples live on assay columns.
theorem sampleCoordinates (cs : List J) (dims : List K)
    (assayRow : J → A) (coord : J → K → B) :
    (cs.map assayRow).zip (block cs dims coord) =
    cs.map (fun j => (assayRow j, dims.map (coord j))) :=
  paired cs assayRow (fun j => dims.map (coord j))

-- A sample map may be many-to-one. A primary selection does not
-- deduplicate repeated measurements, or synthesize missing ones.
theorem primaryFilter (cols : List J) (primary : J → I) (keep : I → Bool) :
    (cols.filter (keep ∘ primary)).map primary = (cols.map primary).filter keep := by
  induction cols with
  | nil => rfl
  | cons j js ih =>
    cases h : keep (primary j) <;> simp [Function.comp_def, h, ← ih]

-- Group by requested primary, preserving repeats and allowing a
-- requested primary to have no observations in a given experiment.
theorem primaryGroups [DecidableEq I] (ids : List I) (cols : List J) (primary : J → I) :
    (ids.flatMap (fun i => cols.filter (fun j => decide (primary j = i)))).map primary =
    ids.flatMap (fun i => (cols.map primary).filter (fun j => decide (j = i))) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.flatMap_cons, List.map_append, ih]
    congr 1
    exact primaryFilter cols primary (fun j => decide (j = i))

-- Variance percentages are calculated with the same total even when
-- the caller requests only a subset of the components.
theorem shares (components : List I) (mass : I → A) (ratio : A → B → C) (total : B) :
    (components.map mass).map (fun x => ratio x total) =
    components.map (fun j => ratio (mass j) total) := by
  simp [List.map_map, Function.comp_def]

theorem prefixShares (components : List I) (k : Nat)
    (mass : I → A) (ratio : A → B → C) (total : B) :
    ((components.take k).map mass).map (fun x => ratio x total) =
    (components.map (fun j => ratio (mass j) total)).take k := by
  simp [List.map_map, Function.comp_def]

-- Horn's stopping rule retains the initial run of acceptable components.
theorem prefixValid (components : List I) (accept : I → Bool) :
    ∀ i ∈ components.takeWhile accept, accept i = true := by
  induction components with
  | nil => simp
  | cons i rest ih =>
    cases h : accept i <;> simp [List.takeWhile, h]
    exact ih

end Yulang.Bioc
