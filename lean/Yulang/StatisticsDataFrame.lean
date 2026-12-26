import Std

/-!
Typed data frames after validation. The index type of a column represents
its valid positions. A join emits an optional source index on each side.
Parsing, representation of indices, hashing and numerical estimates are
outside this model.
-/
namespace Yulang.Statistics.DataFrame

variable {I J H A K L R : Type}

structure Column (I A : Type) where
  values : I → A
  present : I → Bool

def cell (c : Column I A) (i : I) : Option A :=
  if c.present i then some (c.values i) else none

def gather (c : Column I A) (pos : J → Option I) (pad : A) : Column J A :=
  ⟨fun j => ((pos j).map c.values).getD pad,
   fun j => ((pos j).map c.present).getD false⟩

/-- A missing index or a missing source cell never exposes padding. -/
theorem cell_gather (c : Column I A) (pos : J → Option I) (pad : A) (j : J) :
    cell (gather c pos pad) j = (pos j).bind (cell c) := by
  cases h : pos j <;> simp [cell, gather, h]

/-- Row selection can be composed before gathering any payload, including
when a row is duplicated or a join introduced a hole. -/
theorem compose (c : Column I A) (p : J → Option I) (q : H → Option J)
    (a b : A) (h : H) :
    cell (gather (gather c p a) q b) h =
      cell (gather c (fun i => (q i).bind p) a) h := by
  rw [cell_gather, cell_gather]
  cases q h <;> simp [cell_gather]

/-- The two columns have the same validated row domain. Their element
types and the type of the computed column can all be different. -/
def zipPresent {B C : Type} (a : Column I A) (b : Column I B) (f : A → B → C)
    (pad : C) : Column I C :=
  let mask := fun i => a.present i && b.present i
  ⟨fun i => if mask i then f (a.values i) (b.values i) else pad, mask⟩

theorem cell_zip {B C : Type} (a : Column I A) (b : Column I B) (f : A → B → C)
    (pad : C) (i : I) :
    cell (zipPresent a b f pad) i =
      (cell a i).bind (fun x => (cell b i).map (f x)) := by
  cases ha : a.present i <;> cases hb : b.present i <;> simp [cell, zipPresent, ha, hb]

/-- Reordering or repeating rows before a pointwise calculation gives
the same observations, including rows introduced by an outer join. -/
theorem zip_gather {B C : Type} (a : Column I A) (b : Column I B) (f : A → B → C)
    (p : J → Option I) (x : A) (y : B) (z : C) (j : J) :
    cell (zipPresent (gather a p x) (gather b p y) f z) j =
      cell (gather (zipPresent a b f z) p z) j := by
  cases h : p j <;> simp [cell_zip, cell_gather, h]

/-- A missing condition selects neither input. The unselected column
cannot make an observed choice go missing or fill a missing choice. -/
def ifElse (test : Column I Bool) (a b : Column I A) : Column I A :=
  let fromRow := fun i => if test.values i then a else b
  ⟨fun i => (fromRow i).values i, fun i => test.present i && (fromRow i).present i⟩

theorem cell_if_else (test : Column I Bool) (a b : Column I A) (i : I) :
    cell (ifElse test a b) i =
      (cell test i).bind (fun c => if c then cell a i else cell b i) := by
  cases ht : test.present i <;> cases hv : test.values i <;> simp [cell, ifElse, ht, hv]

/-- The output element type can change without changing the set of
observed rows. The value used for padding is unobservable via cell. -/
def mapPresent {B : Type} (a : Column I A) (f : A → B) (pad : B) : Column I B :=
  ⟨fun i => if a.present i then f (a.values i) else pad, a.present⟩

theorem cell_map {B : Type} (a : Column I A) (f : A → B) (pad : B) (i : I) :
    cell (mapPresent a f pad) i = (cell a i).map f := by
  cases h : a.present i <;> simp [cell, mapPresent, h]

/-- A missing input to the predicate cannot silently choose the false
branch. Each observed row is tested using its own value. -/
theorem mapped_condition {B : Type} (x : Column I B) (p : B → Bool)
    (a b : Column I A) (pad : Bool) (i : I) :
    cell (ifElse (mapPresent x p pad) a b) i =
      (cell x i).bind (fun v => if p v then cell a i else cell b i) := by
  rw [cell_if_else, cell_map]
  cases cell x i <;> rfl

/-- Presence itself is always known, even when the payload is absent. -/
def coalesce (a b : Column I A) : Column I A :=
  ifElse ⟨a.present, fun _ => true⟩ a b

theorem cell_coalesce (a b : Column I A) (i : I) :
    cell (coalesce a b) i = (cell a i <|> cell b i) := by
  unfold coalesce
  rw [cell_if_else]
  cases h : a.present i <;> simp [cell, h]

theorem coalesce_assoc (a b c : Column I A) (i : I) :
    cell (coalesce (coalesce a b) c) i = cell (coalesce a (coalesce b c)) i := by
  simp only [cell_coalesce]
  cases cell a i <;> rfl

/-- Grouping by codes retains exactly the members of the original key,
in encounter order. For grouping, K can include missing components. -/
theorem members [DecidableEq K] (key : I → K) (code : I → Nat)
    (correct : ∀ i j, code i = code j ↔ key i = key j) (rows : List I) (i : I) :
    rows.filter (fun j => decide (code j = code i)) =
      rows.filter (fun j => decide (key j = key i)) := by
  simp only [correct]

/-- Positions count rows in a single ordered group, including missing
cells. For an ungrouped column the group is the entire input. -/
def offsetRow (rows : List I) (forward : Bool) (k p : Nat) : Option I :=
  if forward then rows[p + k]? else if k ≤ p then rows[p - k]? else none

theorem offset_zero (rows : List I) (forward : Bool) (p : Nat) :
    offsetRow rows forward 0 p = rows[p]? := by
  cases forward <;> simp [offsetRow]

/-- The two directions use the same pair of local positions. -/
theorem offset_pair (rows : List I) (k p : Nat) (h : p + k < rows.length) :
    offsetRow rows true k p = some rows[p + k] ∧
    offsetRow rows false k (p + k) = some rows[p] := by
  simp [offsetRow, Nat.le_add_left, h, show p < rows.length by omega]

theorem offset_bounds (rows : List I) (k p : Nat) (hp : p < rows.length) :
    (offsetRow rows false k p = none ↔ p < k) ∧
    (offsetRow rows true k p = none ↔ rows.length ≤ p + k) := by
  by_cases h : k ≤ p
  · simp [offsetRow, h, Nat.not_lt.mpr h, show p - k < rows.length by omega]
  · simp [offsetRow, h, Nat.lt_of_not_le h]

/-- A selected source row has the same full key as its destination,
even if the group is interleaved with others in the original table. -/
theorem offset_key [DecidableEq K] (key : I → K) (rows : List I) (i j : I)
    (forward : Bool) (k p : Nat)
    (hit : offsetRow (rows.filter (fun r => decide (key r = key i))) forward k p = some j) :
    key j = key i := by
  have member : j ∈ rows.filter (fun r => decide (key r = key i)) := by
    unfold offsetRow at hit
    split at hit
    · exact List.mem_of_getElem? hit
    · split at hit
      · exact List.mem_of_getElem? hit
      · contradiction
  exact of_decide_eq_true (List.mem_filter.mp member).2

/-- Comparing a cell with its neighbour needs both observations. An
out-of-range position and a missing neighbour both give no result. -/
theorem compare_offset {B : Type} (c : Column I A) (f : A → A → B)
    (rows : I → List I) (rank : I → Nat) (forward : Bool) (k : Nat)
    (pad : A) (out : B) (i : I) :
    let source := fun j => offsetRow (rows j) forward k (rank j)
    cell (zipPresent c (gather c source pad) f out) i =
      (cell c i).bind (fun x => ((source i).bind (cell c)).map (f x)) := by
  simp only [cell_zip, cell_gather]

/-- In each parent group, count from zero at either end. The edge
selectors test for an absent row, never for an absent cell. -/
theorem edge_rows (rows : List I) (k p : Nat) (hp : p < rows.length) :
    (offsetRow rows false k p = none ↔ p < k) ∧
    (offsetRow rows true k p = none ↔ rows.length - 1 - p < k) := by
  obtain ⟨front, back⟩ := offset_bounds rows k p hp
  exact ⟨front, back.trans (by omega)⟩

/-- A local position in one ordered parent group. The first row always
opens a run. Later rows either start a run or inherit the preceding head.
For runs of equal keys, start tests inequality of adjacent optional keys. -/
def runHead (start : Nat → Bool) : Nat → Nat
  | 0 => 0
  | p + 1 => if start (p + 1) then p + 1 else runHead start p

theorem run_head_le (start : Nat → Bool) (p : Nat) : runHead start p ≤ p := by
  induction p with
  | zero => simp [runHead]
  | succ p ih =>
    rw [runHead]
    split <;> omega

/-- Equal labels after an intervening boundary do not rejoin a run. -/
theorem same_run (start : Nat → Bool) (p q : Nat) (h : p ≤ q) :
    runHead start p = runHead start q ↔ ∀ r, p < r → r ≤ q → start r = false := by
  induction q with
  | zero =>
    have : p = 0 := by omega
    subst p
    exact iff_of_true rfl (fun _ a b => by omega)
  | succ q ih =>
    by_cases last : p = q + 1
    · subst p
      exact iff_of_true rfl (fun _ a b => by omega)
    have prev := ih (by omega)
    rw [runHead]
    split
    · rename_i yesStart
      have := run_head_le start p
      exact iff_of_false (by omega) (fun all =>
        Bool.eq_false_iff.mp (all (q + 1) (by omega) (by omega)) yesStart)
    · rename_i noStart
      rw [prev]
      constructor
      · intro all r lo hi
        by_cases hr : r = q + 1
        · subst r
          exact Bool.eq_false_iff.mpr noStart
        · exact all r lo (by omega)
      · exact fun all r lo hi => all r lo (by omega)

/-- Assigning distinct codes to the heads in all parents makes run
identity independent of the interleaving of the parent groups. -/
theorem run_code (start : K → Nat → Bool) (code : K → Nat → Nat)
    (unique : ∀ k p l q, code k p = code l q → k = l ∧ p = q)
    (k l : K) (p q : Nat) (h : p ≤ q) :
    code k (runHead (start k) p) = code l (runHead (start l) q) ↔
      k = l ∧ ∀ r, p < r → r ≤ q → start k r = false := by
  constructor
  · intro eq
    obtain ⟨rfl, heads⟩ := unique _ _ _ _ eq
    exact ⟨rfl, (same_run _ _ _ h).mp heads⟩
  · rintro ⟨rfl, contiguous⟩
    rw [(same_run _ _ _ h).mpr contiguous]

section Scan

variable {S : Type} [DecidableEq K]

/-- Feed a row to one accumulator only if its cell is present. -/
def advance (key : I → K) (c : Column I A) (step : S → A → S)
    (state : K → S) (i : I) : K → S :=
  match cell c i with
  | none => state
  | some x => fun k => if key i = k then step (state k) x else state k

/-- After any prefix, the state of each group agrees with a fold over
just its observations, in input order. A constant key covers a whole
column and a run code resets the state at each boundary. -/
theorem scan_prefix (key : I → K) (c : Column I A) (step : S → A → S)
    (state : K → S) (rows : List I) (k : K) :
    rows.foldl (advance key c step) state k =
      ((rows.filter (fun i => decide (key i = k))).filterMap (cell c)).foldl step (state k) := by
  induction rows generalizing state with
  | nil => rfl
  | cons i rows ih =>
    rw [List.foldl_cons, ih]
    by_cases hit : key i = k <;> cases h : cell c i <;>
      simp [hit, advance, h]

/-- A missing row leaves every group untouched. The value emitted for an
observed row includes its own update. Counts can inspect the state even
when the cell is missing. -/
theorem scan_row {B : Type} (key : I → K) (c : Column I A) (step : S → A → S)
    (emit : S → B) (state : K → S) (i : I) :
    let updated := advance key c step state i
    (cell c i = none → updated = state) ∧
    (cell c i).map (fun _ => emit (updated (key i))) =
      (cell c i).map (fun x => emit (step (state (key i)) x)) := by
  cases h : cell c i <;> simp [advance, h]

end Scan

/-- A join matches only present keys. -/
def matchesKey [DecidableEq K] (x y : Option K) : Bool :=
  match x, y with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Refining codes one column at a time implements conjunction, including
the case of an already missing component. -/
theorem refine [DecidableEq K] [DecidableEq A] (x y : Option K) (u v : Option A) :
    matchesKey (x.bind fun k => u.map (Prod.mk k)) (y.bind fun k => v.map (Prod.mk k)) =
      (matchesKey x y && matchesKey u v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [matchesKey]

def emit (keep : Bool) (l : L) (hits : List R) : List (L × Option R) :=
  if keep && hits.isEmpty then [(l, none)] else hits.map (fun r => (l, some r))

/-- When the index returns right positions in input order, probing it
produces the same sequence as scanning the right input for each left row.
The outer case keeps a single hole when there are no matches. -/
theorem probe [DecidableEq K] (left : L → Option K) (right : R → Option K)
    (ls : List L) (rs : List R) (lookup : K → List R)
    (index : ∀ k, lookup k = rs.filter (fun r => matchesKey (some k) (right r)))
    (keep : Bool) :
    ls.flatMap (fun l => emit keep l (((left l).map lookup).getD [])) =
      ls.flatMap (fun l => emit keep l (rs.filter (fun r => matchesKey (left l) (right r)))) := by
  have row (l : L) : ((left l).map lookup).getD [] =
      rs.filter (fun r => matchesKey (left l) (right r)) := by
    cases left l with
    | none => simp [matchesKey]
    | some k => exact index k
  simp only [row]

/-- Unmatched right rows use the right key even if its cell is missing.
A missing value within an existing left row still belongs to that row. -/
def mergedKey (a : Column L A) (b : Column R A) (i : Option L) (j : Option R) :=
  match i with
  | some l => cell a l
  | none => j.bind (cell b)

theorem key_origin (a : Column L A) (b : Column R A) (l : L) (r : R) :
    mergedKey a b (some l) none = cell a l ∧
    mergedKey a b none (some r) = cell b r ∧
    mergedKey a b (some l) (some r) = cell a l := by
  exact ⟨rfl, rfl, rfl⟩

/-- An abstract head table. Visiting the right input from the end and
prepending each present row preserves input order within each bucket. -/
def rightIndex [DecidableEq K] (key : R → Option K) (rs : List R) : K → List R :=
  rs.foldr (fun r tail k =>
    if matchesKey (some k) (key r) then r :: tail k else tail k) (fun _ => [])

theorem bucket [DecidableEq K] (key : R → Option K) (rs : List R) (k : K) :
    rightIndex key rs k = rs.filter (fun r => matchesKey (some k) (key r)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rightIndex, List.foldr_cons, List.filter_cons] at *
    rw [ih]

theorem indexed_probe [DecidableEq K] (left : L → Option K) (right : R → Option K)
    (ls : List L) (rs : List R) (keep : Bool) :
    ls.flatMap (fun l => emit keep l (((left l).map (rightIndex right rs)).getD [])) =
      ls.flatMap (fun l => emit keep l (rs.filter (fun r => matchesKey (left l) (right r)))) :=
  probe left right ls rs (rightIndex right rs) (bucket right rs) keep

/-- The measurement column varies fastest in the stacked layout. -/
def stacked (width : Nat) (cols : Nat → Column Nat A) : Column Nat A :=
  ⟨fun p => (cols (p % width)).values (p / width),
   fun p => (cols (p % width)).present (p / width)⟩

/-- Widening a unique identifier/key cell looks up its position in the
stacked data. This recovers the original observation, including absence. -/
theorem unstack_cell (cols : Nat → Column Nat A) (width i j : Nat) (hj : j < width) :
    cell (stacked width cols) (width * i + j) = cell (cols j) i := by
  have hw : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  simp [cell, stacked, Nat.mul_add_div hw, Nat.mod_eq_of_lt hj,
    Nat.div_eq_of_lt hj]

def complete (masks : List (I → Bool)) (i : I) : Bool :=
  masks.all (fun mask => mask i)

/-- The same ordered training positions arise whether response and
exposure masks are applied before predictor masks or in a single pass. -/
theorem training_positions (responses predictors : List (I → Bool)) (rows : List I) :
    rows.filter (complete (responses ++ predictors)) =
      (rows.filter (complete responses)).filter (complete predictors) := by
  unfold complete
  simp [List.filter_filter, Bool.and_comm]

/-- An imputer estimates one constant from the observed training positions.
Changing cells outside these positions cannot affect the fitted constant. -/
def fitFill (stat : List A → A) (c : Column I A) (rows : List I) : A :=
  stat (rows.filterMap (cell c))

theorem fit_on_training (stat : List A → A) (c d : Column I A) (train : List I)
    (agree : ∀ i ∈ train, cell c i = cell d i) :
    fitFill stat c train = fitFill stat d train := by
  apply congrArg stat
  induction train with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons, agree i List.mem_cons_self,
      ih (fun j h => agree j (List.mem_cons_of_mem i h))]

/-- Row assembly may gather a repeated or reordered test position before
or after applying its column's fitted constant. -/
def filled (c : Column I A) (fill : A) (i : I) : A := (cell c i).getD fill

theorem fill_positions (c : Column I A) (fill pad : A) (ids : J → I) (j : J) :
    filled (gather c (fun k => some (ids k)) pad) fill j = filled c fill (ids j) := by
  simp [filled, cell_gather]

/-- Text export uses a reserved marker only for absent cells. The
hypothesis on the codec is required only for the observed payloads. -/
def exportCell (c : Column I A) (encode : A → String) (i : I) : String :=
  if c.present i then encode (c.values i) else ""

theorem read_exported (c : Column I A) (encode : A → String)
    (decode : String → Option A) (blank : decode "" = none)
    (ok : ∀ i, c.present i = true → decode (encode (c.values i)) = some (c.values i))
    (i : I) : decode (exportCell c encode i) = cell c i := by
  cases h : c.present i with
  | false => simp [exportCell, cell, h, blank]
  | true => simp [exportCell, cell, h, ok i h]

end Yulang.Statistics.DataFrame
