import Yulang.NestedColumns
import Yulang.CompoundAndMap

/-!
Column allocation after the element type has been resolved (§4b.1).
A closed declaration supplies its own identity and ordered fields. A
tuple uses the same product operation without the declaration wrapper.
The first argument of fold can therefore be initialized from the layout
alone, without inspecting an element of the source.
-/
namespace Yulang.FoldColumns

inductive Layout
  | leaf
  | pair (left right : Layout)
  | named (owner : Nat) (fields : Layout)
  | rows (item : Layout)

structure Named (owner : Nat) (α : Type) where
  fields : α

variable {α : Type}

abbrev Layout.Row (α : Type) : Layout → Type
  | .leaf => α
  | .pair a b => a.Row α × b.Row α
  | .named k f => Named k (f.Row α)
  | .rows a => List (a.Row α)

abbrev Layout.Columns (α : Type) : Layout → Type
  | .leaf => List α
  | .pair a b => a.Columns α × b.Columns α
  | .named k f => Named k (f.Columns α)
  | .rows a => List Nat × a.Columns α

def blank : (t : Layout) → t.Columns α
  | .leaf => []
  | .pair a b => (blank a, blank b)
  | .named _ f => ⟨blank f⟩
  | .rows a => ([], blank a)

def pack : (t : Layout) → List (t.Row α) → t.Columns α
  | .leaf, xs => xs
  | .pair a b, xs => (pack a (xs.map Prod.fst), pack b (xs.map Prod.snd))
  | .named _ f, xs => ⟨pack f (xs.map Named.fields)⟩
  | .rows a, xs => (xs.map List.length, pack a xs.flatten)

def join : (t : Layout) → t.Columns α → t.Columns α → t.Columns α
  | .leaf, a, b => a ++ b
  | .pair s t, a, b => (join s a.1 b.1, join t a.2 b.2)
  | .named _ f, a, b => ⟨join f a.fields b.fields⟩
  | .rows t, a, b => (a.1 ++ b.1, join t a.2 b.2)

-- Read the contents of an initialized cell. At a list boundary even
-- zero lengths consume a position in the parent. The statements below
-- concern columns produced by pack, not arbitrary malformed buffers.
private def splitRows {β : Type} : List Nat → List β → List (List β)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitRows ns (xs.drop n)

private theorem splitRows_flatten {β : Type} (rows : List (List β)) :
    splitRows (rows.map List.length) rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons, List.flatten_cons, splitRows,
      List.take_left, List.drop_left, ih]

def unpack : (t : Layout) → t.Columns α → List (t.Row α)
  | .leaf, xs => xs
  | .pair a b, c => (unpack a c.1).zip (unpack b c.2)
  | .named _ f, c => (unpack f c.fields).map Named.mk
  | .rows a, c => splitRows c.1 (unpack a c.2)

theorem unpack_pack (t : Layout) (xs : List (t.Row α)) : unpack t (pack t xs) = xs := by
  induction t with
  | leaf => rfl
  | pair a b ha hb =>
    simp only [pack, unpack, ha, hb]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]
  | named k f ih => simp [pack, unpack, ih, Function.comp_def]
  | rows a ih => simp only [pack, unpack, ih, splitRows_flatten]

theorem pack_nil (t : Layout) : pack (α := α) t [] = blank t := by
  induction t <;> simp_all [pack, blank]

theorem pack_append (t : Layout) (xs ys : List (t.Row α)) :
    pack t (xs ++ ys) = join t (pack t xs) (pack t ys) := by
  induction t <;> simp_all [pack, join, List.flatten_append]

theorem pack_fold (t : Layout) (blocks : List (List (t.Row α))) :
    blocks.foldl (fun acc xs => join t acc (pack t xs)) (blank t) =
      pack t blocks.flatten := by
  suffices ∀ init : List (t.Row α),
      blocks.foldl (fun acc xs => join t acc (pack t xs)) (pack t init) =
        pack t (init ++ blocks.flatten) by
    simpa only [pack_nil, List.nil_append] using this []
  induction blocks with
  | nil => simp
  | cons x xs ih =>
    intro init
    rw [List.foldl_cons, ← pack_append, ih]
    simp

-- The next statement can read the result of any number of previous
-- updates, including none. No row is required to choose the layout.
theorem read_updates (t : Layout) (blocks : List (List (t.Row α))) :
    unpack t (blocks.foldl (fun acc xs => join t acc (pack t xs)) (blank t)) =
      blocks.flatten := by
  rw [pack_fold, unpack_pack]

-- Covers arbitrary callbacks, including effects and simultaneous updates
-- of tuple components, provided each lowered step commutes with encoding.
theorem fold_encoded {M : Type → Type} [Monad M] [LawfulMonad M]
    {X State Registers : Type} (encode : State → Registers)
    (step : State → X → M State) (run : Registers → X → M Registers)
    (commutes : ∀ s x, run (encode s) x = encode <$> step s x)
    (xs : List X) (init : State) :
    xs.foldlM run (encode init) = encode <$> xs.foldlM step init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, commutes, bind_map_left, ih, map_bind]

-- §3c.1. An accumulator with heterogeneous elements is a list of
-- packets. Unpacking its snapshot before the callback and packing the
-- next list afterwards preserves the ordered monadic computation, even
-- when a step drops, duplicates or permutes earlier items.
theorem packed_fold {M : Type → Type} [Monad M] [LawfulMonad M] {X β γ : Type}
    (pack : β → γ) (read : γ → β) (roundtrip : ∀ x, read (pack x) = x)
    (xs : List X) (init : List β) (step : List β → X → M (List β)) :
    xs.foldlM (fun packets x => do
      let next ← step (packets.map read) x
      pure (next.map pack)) (init.map pack) =
    List.map pack <$> xs.foldlM step init := by
  have inverse : read ∘ pack = id := funext roundtrip
  apply fold_encoded (List.map pack) step
  intro acc x
  simp only [List.map_map, inverse, List.map_id, bind_pure_comp]

-- The append case keeps the whole previous sequence of packets.
-- A suffix may depend on the old accumulator and may perform effects.
-- A slice of the old prefix would not satisfy this step equation.
theorem packed_append_fold {M : Type → Type} [Monad M] [LawfulMonad M] {X β γ : Type}
    (pack : β → γ) (read : γ → β) (roundtrip : ∀ x, read (pack x) = x)
    (xs : List X) (init : List β) (suffix : List β → X → M (List β)) :
    xs.foldlM (fun packets x => do
      let more ← suffix (packets.map read) x
      pure (packets ++ more.map pack)) (init.map pack) =
    List.map pack <$> xs.foldlM (fun acc x => do pure (acc ++ (← suffix acc x))) init := by
  have inverse : read ∘ pack = id := funext roundtrip
  refine fold_encoded (List.map pack) _ _ ?_ xs init
  intro acc x
  simp [inverse]

-- A resolved callback result supplies t before we see the first item.
-- The encoded traversal evaluates f once per position, in the instance's
-- order, including duplicates. Empty inputs just return blank columns.
theorem map_from_result {M : Type → Type} [Monad M] [LawfulMonad M]
    {X : Type} (t : Layout) (f : X → M (t.Row α)) (xs : List X) :
    xs.foldlM (fun acc x => do pure (join t acc (pack t [← f x]))) (blank t) =
      (pack t <$> xs.mapM f) := by
  have step := fold_encoded (pack t)
    (fun acc x => do pure (acc ++ [← f x]))
    (fun acc x => do pure (join t acc (pack t [← f x])))
    (by intro s x; simp [pack_append]) xs []
  rw [pack_nil, CompoundAndMap.map_trace] at step
  simpa using step

end Yulang.FoldColumns
