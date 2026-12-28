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

-- §3c.6. A resolved field path and index identify one location.
-- Fix the index before reading the old element. Even a sibling in
-- the same field keeps its value from the store after the RHS.
theorem indexed_field_before_rhs {κ : Type} [DecidableEq κ] (field : ι)
    (index : StateM (Store (ι × κ) α) κ) (op : α → β → α)
    (rhs : StateM (Store (ι × κ) α) β) (s t u : Store (ι × κ) α) (i : κ) (v : β)
    (hi : index.run s = (i, t)) (hv : rhs.run t = (v, u)) (path : ι) (j : κ) :
    ((compound (do let k ← index; pure (field, k)) op rhs).run s).2 (path, j) =
      if path = field ∧ j = i then op (t (field, i)) v else u (path, j) := by
  have locate : (show StateM (Store (ι × κ) α) (ι × κ) from
      do let k ← index; pure (field, k)).run s = ((field, i), t) := by
    simp [hi]
    rfl
  rw [read_before_rhs _ op rhs s t u (field, i) v locate hv]
  simp

-- §3c.6. Split a resolved nested path at an indexed step. The prefix
-- and suffix each run once in source order. A suffix can itself be
-- another such path, or a pure field selection. The leaf read sees
-- the store after both steps, and untouched leaves see the final store.
theorem nested_before_rhs {κ : Type} [DecidableEq κ]
    (outer : StateM (Store (ι × κ) α) ι)
    (inner : StateM (Store (ι × κ) α) κ) (op : α → β → α)
    (rhs : StateM (Store (ι × κ) α) β) (s t u w : Store (ι × κ) α)
    (i : ι) (j : κ) (v : β)
    (hi : outer.run s = (i, t)) (hj : inner.run t = (j, u))
    (hv : rhs.run u = (v, w)) (path : ι × κ) :
    ((compound (do let a ← outer; let b ← inner; pure (a, b)) op rhs).run s).2 path =
      if path = (i, j) then op (u (i, j)) v else w path := by
  have locate : (show StateM (Store (ι × κ) α) (ι × κ) from
      do let a ← outer; let b ← inner; pure (a, b)).run s = ((i, j), u) := by
    change (((outer.run s).1, (inner.run (outer.run s).2).1),
      (inner.run (outer.run s).2).2) = _
    rw [hi]
    simp [hj]
  rw [read_before_rhs _ op rhs s u w (i, j) v locate hv]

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

-- A specialized prefix can end at any offset, even beyond the last
-- element. Only the remaining traversal needs packed accumulator slots.
theorem fold_prefix_snapshot {m : Type → Type} [Monad m] [LawfulMonad m] {γ : Type}
    (pack : α → γ) (unpack : γ → α) (roundtrip : ∀ x, unpack (pack x) = x)
    (step : α → β → m α) (xs : List β) (z : α) (n : Nat) :
    (do
      let a ← (xs.take n).foldlM step z
      (xs.drop n).foldlM (fun acc x => do pure (pack (← step (unpack acc) x))) (pack a)) =
      (do pure (pack (← xs.foldlM step z))) := by
  simp only [fold_snapshot pack unpack roundtrip]
  have join : xs.foldlM step z =
      ((xs.take n).foldlM step z >>= fun a => (xs.drop n).foldlM step a) := by
    rw [← List.foldlM_append, List.take_append_drop]
  rw [join, bind_assoc]

end Yulang.CompoundAndMap
