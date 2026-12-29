import Yulang.MappedColumns
import Yulang.SequenceSources

/-!
§3c.1, §4b.1. The layout of a free companion column can be supplied by
a mapper input or capture only at an exact occurrence. Work on the
already projected graph. Different input ids can be instantiated
independently. A concrete producer has a layout independent of them.
-/
namespace Yulang.ColumnOrigins

open FoldColumns SequenceSources

/-- Reverse value edges, input occurrences with their variable ids,
and ports with a nonempty constant lower bound. -/
structure Query where
  edges : List Edge
  root : Nat
  inputs : List (Nat × Nat)
  fixed : List Nat

variable (q : Query)

def From (x : Nat) : Prop :=
  ∃ p, (p,x) ∈ q.inputs ∧ Reached q.edges [q.root] p

def Rigid (p : Nat) : Prop := p ∈ q.fixed ∧ Reached q.edges [q.root] p

def Exact (x : Nat) : Prop :=
  (∀ y, From q y ↔ y = x) ∧ ¬ ∃ p, Rigid q p

/-- The supplied layout must occur, and no other layout may occur.
An output without inputs or lower bounds supplies no layout. -/
def Fits (fixed env : Nat → Layout) (x : Nat) : Prop :=
  ∀ t, ((∃ y, From q y ∧ env y = t) ∨ (∃ p, Rigid q p ∧ fixed p = t)) ↔ t = env x

def plain (_ : Nat) : Layout := .leaf

def mark (x y : Nat) : Layout := if y = x then .rows .leaf else .leaf

variable {q} {x : Nat}

theorem Exact.fits (h : Exact q x) (fixed env : Nat → Layout) :
    Fits q fixed env x := by
  intro t
  constructor
  · rintro (⟨y, fromY, rfl⟩ | ⟨p, rigid, rfl⟩)
    · rw [(h.1 y).mp fromY]
    · exact (h.2 ⟨p, rigid⟩).elim
  · rintro rfl
    exact .inl ⟨x, (h.1 x).mpr rfl, rfl⟩

/-- Two tests suffice. Give all free inputs a scalar layout, then
change only the proposed source to a nested sequence. This works for
any fixed choice of the concrete producers' layouts. -/
theorem two_iff (fixed : Nat → Layout) :
    Fits q fixed plain x ∧ Fits q fixed (mark x) x ↔ Exact q x := by
  refine ⟨?_, fun h => ⟨h.fits _ _, h.fits _ _⟩⟩
  rintro ⟨a,b⟩
  have flexible : ¬ ∃ p, Rigid q p := by
    rintro ⟨p,hp⟩
    have u := (a (fixed p)).mp (.inr ⟨p,hp,rfl⟩)
    have v := (b (fixed p)).mp (.inr ⟨p,hp,rfl⟩)
    have bad := u.symm.trans v
    simp [plain, mark] at bad
  have only : ∀ y, From q y → y = x := by
    intro y hy
    have eq := (b (mark x y)).mp (.inl ⟨y,hy,rfl⟩)
    by_cases same : y = x
    · exact same
    · simp [mark, same] at eq
  refine ⟨fun y => ⟨only y, ?_⟩, flexible⟩
  rintro rfl
  rcases (a (plain y)).mpr rfl with ⟨z,hz,_⟩ | ⟨p,hp,_⟩
  · exact (only z hz) ▸ hz
  · exact (flexible ⟨p,hp⟩).elim

theorem exact_iff (fixed : Nat → Layout) :
    Exact q x ↔ ∀ env, Fits q fixed env x :=
  ⟨fun h => h.fits fixed, fun h => (two_iff fixed).mp ⟨h plain,h (mark x)⟩⟩

theorem unique (a : Exact q x) {y : Nat} (b : Exact q y) : x = y :=
  (b.1 x).mp ((a.1 x).mpr rfl)

variable (q)

/-- A duplicate route does not provide a second input. -/
def select (ids : List Nat) (rigid : Bool) : Option Nat :=
  match ids with
  | [] => none
  | x :: xs => if !rigid && xs.all (· == x) then some x else none

theorem select_iff (ids : List Nat) (rigid : Bool) :
    select ids rigid = some x ↔ (∀ y, y ∈ ids ↔ y = x) ∧ rigid = false := by
  cases ids with
  | nil => simp [select]
  | cons y ys =>
    simp only [select, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
    split
    · rename_i h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨fun z => ⟨fun hz => (List.mem_cons.mp hz).elim id (h.2 z),
          fun eq => List.mem_cons.mpr (.inl eq)⟩, h.1⟩
      · intro h'
        exact (h'.1 y).mp List.mem_cons_self
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨all, no⟩
      have eq := (all y).mp List.mem_cons_self
      exact h ⟨no, fun z hz => ((all z).mp (List.mem_cons_of_mem _ hz)).trans eq.symm⟩

def check (ids : List Nat) (rigid : Bool) (picked : Option Nat) : Bool :=
  match scan q.edges (1 + q.edges.length) [q.root] [] with
  | none => false
  | some seen =>
    let got := (q.inputs.filter (fun v => seen.contains v.1)).map Prod.snd
    got.all ids.contains && ids.all got.contains &&
      (q.fixed.any seen.contains == rigid) && (select ids rigid == picked)

theorem check_iff (ids : List Nat) (rigid : Bool) (picked : Option Nat) :
    check q ids rigid picked = true ↔
      (∀ y, y ∈ ids ↔ From q y) ∧ (rigid = true ↔ ∃ p, Rigid q p) ∧
        (∀ z, picked = some z ↔ Exact q z) := by
  obtain ⟨seen, ok, reachable⟩ := complete q.edges [q.root]
  change scan q.edges (1 + q.edges.length) [q.root] [] = some seen at ok
  let got := (q.inputs.filter (fun v => seen.contains v.1)).map Prod.snd
  have mem : ∀ y, y ∈ got ↔ From q y := by
    intro y
    simp only [got, List.mem_map, List.mem_filter, List.contains_iff_mem, reachable, From]
    exact ⟨fun ⟨⟨p, _⟩,⟨a,b⟩,rfl⟩ => ⟨p,a,b⟩, fun ⟨p,a,b⟩ => ⟨(p,y),⟨a,b⟩,rfl⟩⟩
  have pin : q.fixed.any seen.contains = rigid ↔ (rigid = true ↔ ∃ p, Rigid q p) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.contains_iff_mem, reachable, Rigid]
    exact Iff.comm
  have choice (names : ∀ y, y ∈ ids ↔ From q y) (flag : rigid = true ↔ ∃ p, Rigid q p)
      (z : Nat) : select ids rigid = some z ↔ Exact q z := by
    simp only [select_iff, names, Exact, ← flag, Bool.not_eq_true]
  rw [check, ok]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, pin]
  constructor
  · rintro ⟨⟨⟨left,right⟩,flag⟩,rfl⟩
    have names : ∀ y, y ∈ ids ↔ From q y :=
      fun y => (Iff.intro (right y) (left y)).trans (mem y)
    exact ⟨names, flag, choice names flag⟩
  · rintro ⟨names,flag,sound⟩
    refine ⟨⟨⟨fun y hy => (names y).mpr ((mem y).mp hy), ?_⟩, flag⟩, ?_⟩
    · intro y hy
      exact (mem y).mpr ((names y).mp hy)
    · cases h : select ids rigid with
      | some z => exact ((sound z).mpr ((choice names flag z).mp h)).symm
      | none =>
        cases hp : picked with
        | none => rfl
        | some z =>
          have bad := (choice names flag z).mpr ((sound z).mp hp)
          rw [h] at bad
          contradiction

variable {q} {ids : List Nat} {rigid : Bool} {picked : Option Nat}

/-- Read a verified selection directly as a statement about layouts,
including unreachable sources and shared intermediate ports. -/
theorem checked_iff (ok : check q ids rigid picked = true) (fixed : Nat → Layout) :
    picked = some x ↔ ∀ env, Fits q fixed env x :=
  ((check_iff q ids rigid picked).mp ok).2.2 x |>.trans (exact_iff fixed)

/-- When there is no reusable input, either one of the two trials
fails for each proposed source, or both do. -/
theorem none_iff (ok : check q ids rigid picked = true) (fixed : Nat → Layout) :
    picked = none ↔ ∀ z, ¬ (Fits q fixed plain z ∧ Fits q fixed (mark z) z) := by
  have valid := ((check_iff q ids rigid picked).mp ok).2.2
  constructor
  · intro empty z agrees
    have same := (valid z).mpr ((two_iff fixed).mp agrees)
    rw [empty] at same
    contradiction
  · intro trials
    cases h : picked with
    | none => rfl
    | some z => exact (trials z ((two_iff fixed).mpr ((valid z).mp h))).elim

-- A cycle, repeated observations of one variable and an unrelated
-- rigid port. A second input can have the same layout on one call.
example : check ⟨[(0,1), (1,0), (1,2)], 0, [(0,7), (2,7), (4,9)], [4]⟩
    [7] false (some 7) = true := by decide +kernel

example : check ⟨[(0,1), (1,0), (1,2)], 0, [(0,7), (2,9)], []⟩
    [7,9] false (some 7) = false := by decide +kernel

example : check ⟨[(0,1)], 0, [(0,7)], [1]⟩ [7] true none = true := by decide +kernel

example : check ⟨[], 0, [], []⟩ [] false none = true := by decide +kernel

end Yulang.ColumnOrigins
