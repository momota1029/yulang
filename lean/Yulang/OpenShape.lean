import Yulang.TypeConstraintGraph

/-!
# Common outer constructors of open type terms

Inspect each head once, stopping at the first mismatch. Variables
under a constructor keep their indices, including those in both
rows of an arrow. A variable at the head prevents decomposition.
-/

namespace Yulang.OpenGraph

open Inference
variable {m : Nat}
local notation "T" => TyTerm (Fin m)
local notation "R" => RowTerm (Fin m)

inductive Shape (m : Nat) where
  | pair (ps : List (TyTerm (Fin m) × TyTerm (Fin m)))
  | tag (i : Nat) (ts : List (TyTerm (Fin m)))
  | arrow (ps : List (TyTerm (Fin m) × RowTerm (Fin m) × TyTerm (Fin m) × RowTerm (Fin m)))

def Shape.unpack : Shape m → List T
  | .pair ps => ps.map fun z => .pair z.1 z.2
  | .tag i ts => ts.map fun t => .variant i t
  | .arrow ps => ps.map fun z => .arrow z.1 z.2.1 z.2.2.1 z.2.2.2

private def asPair : T → Option (T × T)
  | .pair x y => some (x, y)
  | _ => none

private def asTag (i : Nat) : T → Option T
  | .variant j x => if i = j then some x else none
  | _ => none

private def asArrow : T → Option (T × R × T × R)
  | .arrow x r y s => some (x, r, y, s)
  | _ => none

def shape : List T → Option (Shape m)
  | .pair x y :: xs => (xs.mapM asPair).map fun rest => .pair ((x, y) :: rest)
  | .variant i x :: xs => (xs.mapM (asTag i)).map fun rest => .tag i (x :: rest)
  | .arrow x r y s :: xs => (xs.mapM asArrow).map fun rest => .arrow ((x, r, y, s) :: rest)
  | _ => none

private theorem unmap {α β : Type u} (f : α → Option β) (g : β → α)
    (undo : ∀ a b, f a = some b → g b = a)
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, hit, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [List.map_cons, undo _ _ first, ih hit]

theorem shape_exact {xs : List T} {v : Shape m} (h : shape xs = some v) :
    v.unpack = xs := by
  unfold shape at h
  split at h <;> try contradiction
  · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Shape.unpack, List.map_cons]
    refine congrArg (List.cons _) (unmap asPair _ ?_ found)
    intro a b hit
    cases a <;> cases hit
    rfl
  · rename_i i x xs
    obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Shape.unpack, List.map_cons]
    refine congrArg (List.cons _) (unmap (asTag i) _ ?_ found)
    intro a b hit
    cases a <;> rw [asTag] at hit <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    subst_vars
    rfl
  · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Shape.unpack, List.map_cons]
    refine congrArg (List.cons _) (unmap asArrow _ ?_ found)
    intro a b hit
    cases a <;> cases hit
    rfl

private theorem map_all {α β γ δ : Type u} {f : α → Option β} {g : List β → γ}
    {c : γ → δ} {xs : List α} (ok : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ps, (xs.mapM f).map (fun rest => c (g rest)) = some (c ps) := by
  suffices ∃ ys, xs.mapM f = some ys by
    obtain ⟨ys, h⟩ := this
    exact ⟨g ys, by rw [h]; rfl⟩
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := ok x (by simp)
    obtain ⟨ys, tail⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    exact ⟨y :: ys, by rw [List.mapM_cons, head, tail]; rfl⟩

theorem shape_of_pair {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a b, x = .pair a b) :
    ∃ ps, shape xs = some (.pair ps) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, b, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨l, r, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  exact ⟨(l, r), rfl⟩

theorem shape_of_tag (i : Nat) {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a, x = .variant i a) :
    ∃ ts, shape xs = some (.tag i ts) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨t, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  refine ⟨t, ?_⟩
  change (if i = i then some t else none) = some t
  simp

theorem shape_of_arrow {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a r b s, x = .arrow a r b s) :
    ∃ ps, shape xs = some (.arrow ps) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, r, b, s, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨l, u, t, v, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  exact ⟨(l, u, t, v), rfl⟩


end Yulang.OpenGraph
