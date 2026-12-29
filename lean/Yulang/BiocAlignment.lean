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

-- The right table has positions J and keys K. On keys selected by the
-- caller, lookup is a right inverse for its key column. Extra fields
-- therefore agree with their keyed values, in left-hand order. The same
-- statement covers observation -> primary when several keys coincide.
theorem attachFields (ids : List I) (label : I → A) (key : I → K)
    (lookup : K → J) (rightKey : J → K) (field : K → B)
    (hit : ∀ i ∈ ids, rightKey (lookup (key i)) = key i) :
    (ids.map label).zip (((ids.map key).map lookup).map (field ∘ rightKey)) =
      ids.map (fun i => (label i, field (key i))) := by
  rw [List.map_map, List.map_map, paired]
  apply List.map_congr_left
  intro i hi
  simp [hit i hi]

-- A second selection after alignment must follow the same source
-- positions as a direct join, with no distinctness premise on the
-- primary positions. The sample ID always comes from the observation.
theorem projectPrimary (obs : List I) (sampleId : I → A)
    (primary : I → J) (row : J → B) :
    (obs.map sampleId).zip ((obs.map primary).map row) =
      obs.map (fun i => (sampleId i, row (primary i))) := by
  rw [List.map_map, paired]
  rfl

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

-- Colour and shape belong to the same sample as the two coordinates,
-- including under a reordered choice of axes or repeated observations.
theorem scoreMarkers (samples : List I) (colour : I → A) (shape : I → B)
    (score : I → J → C) (x y : J) :
    ((samples.map colour).zip (samples.map shape)).zip
      ((samples.map (fun s => score s x)).zip (samples.map (fun s => score s y))) =
    samples.map (fun s => ((colour s, shape s), (score s x, score s y))) := by
  rw [paired, paired, paired]

-- The cumulative values are given. Failing to reach the requested
-- percentage in a truncated spectrum must not select the last axis.
def firstCount (reached : A → Bool) : List A → Option Nat
  | [] => none
  | a :: rest => if reached a then some 1 else (firstCount reached rest).map Nat.succ

theorem firstCount_hit (reached : A → Bool) (before after : List A) (a : A)
    (skip : ∀ x ∈ before, reached x = false) (hit : reached a = true) :
    firstCount reached (before ++ a :: after) = some (before.length + 1) := by
  induction before with
  | nil => simp [firstCount, hit]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at skip
    simp [firstCount, skip.1, ih skip.2]

theorem firstCount_miss (reached : A → Bool) (values : List A)
    (skip : ∀ x ∈ values, reached x = false) : firstCount reached values = none := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at skip
    simp [firstCount, skip.1, ih skip.2]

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

-- The reader can inspect a different backing store for each assay.
-- Moving a selection into the reader preserves evaluation order even
-- for effectful reads, provided the index maps are already resolved.
section Views

variable {m : Type → Type} [Monad m] {X Y Z : Type}

def collect (ks : List K) (rs : List I) (cs : List J) (read : K → I → J → m A) :
    m (List (List (List A))) :=
  ks.mapM fun k => rs.mapM fun i => cs.mapM (read k i)

variable [LawfulMonad m]

theorem collect_reindex (ks : List K) (rs : List I) (cs : List J)
    (layer : K → X) (row : I → Y) (col : J → Z) (read : X → Y → Z → m A) :
    collect (ks.map layer) (rs.map row) (cs.map col) read =
    collect ks rs cs (fun k i j => read (layer k) (row i) (col j)) := by
  simp only [collect, List.mapM_map, Function.comp_def]

private theorem agree (keys : List I) (f g : I → m A) (h : ∀ i ∈ keys, f i = g i) :
    keys.mapM f = keys.mapM g := by
  induction keys with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

-- Changing any unselected assay, row or column cannot affect a read.
theorem collect_congr (ks : List K) (rs : List I) (cs : List J)
    (f g : K → I → J → m A)
    (h : ∀ k ∈ ks, ∀ i ∈ rs, ∀ j ∈ cs, f k i j = g k i j) :
    collect ks rs cs f = collect ks rs cs g := by
  apply agree
  intro k hk
  apply agree
  intro i hi
  exact agree cs _ _ (h k hk i hi)

end Views

section Figures

-- Exact identities for the sampled curve and the loading plots.
-- The sampler supplies three normalized weights; the fourth is the
-- complement. This is one coordinate, so the same result holds for y.
variable {F : Type} [Lean.Grind.CommRing F]

def outlineSample (u v w a b c d : F) : F :=
  b + (u * (a - b) + v * (c - b) + w * (d - b))

theorem outlineAffine (u v w a b c d scale shift : F) :
    outlineSample u v w (scale*a + shift) (scale*b + shift)
        (scale*c + shift) (scale*d + shift) =
      scale * outlineSample u v w a b c d + shift := by
  unfold outlineSample
  grind

private theorem sumShares (xs : List F) (factor : F) :
    (xs.map (fun x => x*x*factor)).sum =
    (xs.map (fun x => x*x)).sum * factor := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

-- The order after ranking is given. Only a nonzero full-column
-- denominator with an inverse is assumed, independent of the cut.
theorem loadingCoverage (shown rest : List F) (inv : F)
    (normalized : ((shown ++ rest).map (fun x => x*x)).sum * inv = 1) :
    (shown.map (fun x => x*x*(100*inv))).sum +
      (rest.map (fun x => x*x*(100*inv))).sum = 100 := by
  letI : Std.Associative (fun x y : F => x + y) := ⟨by intros; grind⟩
  letI : Std.LeftIdentity (fun x y : F => x + y) (0 : F) := {}
  letI : Std.LawfulLeftIdentity (fun x y : F => x + y) (0 : F) := ⟨by intro; grind⟩
  rw [← List.sum_append, ← List.map_append, sumShares]
  grind

end Figures

end Yulang.Bioc
