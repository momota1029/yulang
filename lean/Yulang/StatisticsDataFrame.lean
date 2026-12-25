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

/-- Grouping by codes retains exactly the members of the original key,
in encounter order. For grouping, K can include missing components. -/
theorem members [DecidableEq K] (key : I → K) (code : I → Nat)
    (correct : ∀ i j, code i = code j ↔ key i = key j) (rows : List I) (i : I) :
    rows.filter (fun j => decide (code j = code i)) =
      rows.filter (fun j => decide (key j = key i)) := by
  simp only [correct]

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

end Yulang.Statistics.DataFrame
