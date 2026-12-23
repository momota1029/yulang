import Std

/-! Resolved paths and finite traversal traces only. A store models a
    family of disjoint, valid locations. Name resolution, failure and
    effect handlers are outside this model. -/
namespace Yulang.CompoundAndMap

variable {ι α β : Type} [DecidableEq ι]

abbrev Store (ι α : Type) := ι → α

def compound (locate : StateM (Store ι α) ι) (op : α → β → α)
    (rhs : StateM (Store ι α) β) : StateM (Store ι α) Unit := do
  let i ← locate
  let left := (← get) i
  let right ← rhs
  modify fun current j => if j = i then op left right else current j

theorem read_before_rhs (locate : StateM (Store ι α) ι) (op : α → β → α)
    (rhs : StateM (Store ι α) β) (s t u : Store ι α) (i : ι) (v : β)
    (hi : locate.run s = (i, t)) (hv : rhs.run t = (v, u)) :
    (compound locate op rhs).run s =
      ((), fun j => if j = i then op (t i) v else u j) := by
  change ((), fun j => if j = (locate.run s).1 then
    op ((locate.run s).2 (locate.run s).1) (rhs.run (locate.run s).2).1
    else (rhs.run (locate.run s).2).2 j) = _
  rw [hi]
  simp [hv]

-- The trace is in the instance's order and may contain duplicates.
theorem map_trace {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → m β)
    (xs : List α) (init : List β) :
    xs.foldlM (fun acc x => do pure (acc ++ [← f x])) init =
      (do pure (init ++ (← xs.mapM f))) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldlM, List.mapM_cons, bind_assoc, pure_bind, ih]
    simp

-- A loop may store a tagged snapshot across the back edge. Provided
-- unpack recovers each stored value, this transformation preserves
-- the complete monadic traversal, including the empty path.
theorem fold_snapshot {m : Type → Type} [Monad m] [LawfulMonad m] {γ : Type}
    (pack : α → γ) (unpack : γ → α) (roundtrip : ∀ x, unpack (pack x) = x)
    (step : α → β → m α) (xs : List β) (z : α) :
    xs.foldlM (fun acc x => do pure (pack (← step (unpack acc) x))) (pack z) =
      (do pure (pack (← xs.foldlM step z))) := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldlM, roundtrip, bind_assoc, pure_bind, ih]

end Yulang.CompoundAndMap
