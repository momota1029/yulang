import Yulang.NestedColumns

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

end Yulang.FoldColumns
