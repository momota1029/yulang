import Yulang.StructuralForced

/-!
# Homogeneous heads in a batch of structural types

Inspect the outer constructor once per input and stop on the first
mismatch. Keep the components in encounter order, including both signed
rows of each arrow. A repeated base needs only its multiplicity.
-/
namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K

inductive Shape (d : Nat) (K : Type u) where
  | base (b : Inference.Base) (n : Nat)
  | pair (ps : List (Ty d K × Ty d K))
  | tag (i : Nat) (ts : List (Ty d K))
  | arrow (ps : List (Ty d K × Directed.Row d K × Ty d K × Directed.Row d K))

def Shape.unpack : Shape d K → List T
  | .base b n => List.replicate n (.base b)
  | .pair ps => ps.map fun z => .pair z.1 z.2
  | .tag i ts => ts.map fun t => .variant i t
  | .arrow ps => ps.map fun z => .arrow z.1 z.2.1 z.2.2.1 z.2.2.2

private def countBase (b : Inference.Base) : Nat → List T → Option Nat
  | n, [] => some n
  | n, .base c :: xs => if c = b then countBase b (n + 1) xs else none
  | _, _ => none

private def asPair : T → Option (T × T)
  | .pair x y => some (x, y)
  | _ => none

private def asTag (i : Nat) : T → Option T
  | .variant j x => if i = j then some x else none
  | _ => none

private def asArrow : T → Option (T × R × T × R)
  | .arrow x r y s => some (x, r, y, s)
  | _ => none

def shape : List T → Option (Shape d K)
  | .base b :: xs => (countBase b 1 xs).map (.base b)
  | .pair x y :: xs => (xs.mapM asPair).map fun rest => .pair ((x, y) :: rest)
  | .variant i x :: xs => (xs.mapM (asTag i)).map fun rest => .tag i (x :: rest)
  | .arrow x r y s :: xs => (xs.mapM asArrow).map fun rest => .arrow ((x, r, y, s) :: rest)
  | _ => none

private theorem countBase_exact {b : Inference.Base} {n m : Nat} {xs : List T}
    (h : countBase b n xs = some m) :
    List.replicate m (.base b : T) = List.replicate n (.base b) ++ xs := by
  induction xs generalizing n with
  | nil =>
    cases h
    rw [List.append_nil]
  | cons x xs ih =>
    cases x <;> rw [countBase] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i eq
    subst_vars
    rw [ih h, ← List.replicate_append_replicate, List.append_assoc]
    rfl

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

theorem shape_exact {xs : List T} {v : Shape d K} (h : shape xs = some v) :
    v.unpack = xs := by
  unfold shape at h
  split at h <;> try contradiction
  · obtain ⟨n, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact countBase_exact found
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

end Yulang.StructuralDecisions.Batch
