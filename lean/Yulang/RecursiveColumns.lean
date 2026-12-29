import Yulang.PacketLayouts

/-!
# Closed column layouts on recursive returns (§4.7, §6.5)

A back edge has to receive the whole result before the enclosing branch
can finish. Fix the item layout once, including when a branch returns
the empty sequence. Model scalar lanes, products and length-prefixed
payloads (lists, or zero/one for an option). A length may be arbitrary,
so the proof also covers empty payloads and adjacent nested lists.

An evaluation tree records one *finite* expansion of a call and the
concatenations in its body. We prove that starting every recursive
return with the same columns and appending lane by lane preserves
precisely the ordered rows, including the division into payloads.
The resolved layout and tree are inputs. Selection of a layout from a
source type, register allocation and termination are outside this model.
-/
namespace Yulang.RecursiveColumns

open PacketLayouts (Layout)

def Row : Layout → Type
  | .leaf => Nat
  | .unary _ a => List (Row a)
  | .pair a b => Row a × Row b

def Columns : Layout → Type
  | .leaf => List Nat
  | .unary _ a => List Nat × Columns a
  | .pair a b => Columns a × Columns b

def pack : (a : Layout) → List (Row a) → Columns a
  | .leaf, xs => xs
  | .unary _ a, xs =>
      let ys : List (List (Row a)) := xs
      (ys.map List.length, pack a ys.flatten)
  | .pair a b, xs =>
      let ys : List (Row a × Row b) := xs
      (pack a (ys.map Prod.fst), pack b (ys.map Prod.snd))

def append : (a : Layout) → Columns a → Columns a → Columns a
  | .leaf, xs, ys => List.append (α := Nat) xs ys
  | .unary _ a, xs, ys =>
      let x : List Nat × Columns a := xs
      let y : List Nat × Columns a := ys
      (x.1 ++ y.1, append a x.2 y.2)
  | .pair a b, xs, ys =>
      let x : Columns a × Columns b := xs
      let y : Columns a × Columns b := ys
      (append a x.1 y.1, append b x.2 y.2)

theorem append_pack (a : Layout) (xs ys : List (Row a)) :
    append a (pack a xs) (pack a ys) = pack a (xs ++ ys) := by
  induction a with
  | leaf => rfl
  | unary _ a ih =>
    simp [pack, append, ih, Row, Columns]
    exact ⟨List.map_append.symm, congrArg (pack a) List.flatten_append.symm⟩
  | pair a b ih jh =>
    simp [pack, append, ih, jh, Row, Columns]
    exact ⟨congrArg (pack a) List.map_append.symm, congrArg (pack b) List.map_append.symm⟩

theorem lengths_injective {α : Type} (xs ys : List (List α))
    (len : xs.map List.length = ys.map List.length)
    (flat : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at len
      simp only [List.flatten_cons] at flat
      have head : x = y := by
        have h := congrArg (List.take x.length) flat
        rw [List.take_left, len.1, List.take_left] at h
        exact h
      subst y
      simp only [List.append_cancel_left_eq] at flat
      rw [ih ys len.2 flat]

theorem fields_injective {α β : Type} (xs ys : List (α × β))
    (left : xs.map Prod.fst = ys.map Prod.fst)
    (right : xs.map Prod.snd = ys.map Prod.snd) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at left
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at left right
      rw [Prod.ext left.1 right.1, ih ys left.2 right.2]

theorem pack_injective (a : Layout) (xs ys : List (Row a))
    (h : pack a xs = pack a ys) : xs = ys := by
  induction a with
  | leaf => exact h
  | unary _ a ih =>
    have h := Prod.mk.inj h
    exact lengths_injective xs ys h.1 (ih _ _ h.2)
  | pair a b ih jh =>
    have h := Prod.mk.inj h
    exact fields_injective xs ys (ih _ _ h.1) (jh _ _ h.2)

inductive Trace (a : Layout) where
  | empty
  | emit (value : Row a)
  | concat (left right : Trace a)
  | call (body : Trace a)

variable {a : Layout}

def rows : Trace a → List (Row a)
  | .empty => []
  | .emit x => [x]
  | .concat l r => rows l ++ rows r
  | .call body => rows body

def run : Trace a → Columns a
  | .empty => pack a []
  | .emit x => pack a [x]
  | .concat l r => append a (run l) (run r)
  | .call body => run body

theorem run_eq (p : Trace a) : run p = pack a (rows p) := by
  induction p <;> simp_all [rows, run, append_pack]

theorem exact_iff (p q : Trace a) : run p = run q ↔ rows p = rows q := by
  rw [run_eq, run_eq]
  exact ⟨pack_injective a _ _, congrArg (pack a)⟩

theorem inorder (l r : Trace a) (x : Row a) :
    run (.concat (.concat (.call l) (.emit x)) (.call r)) =
      pack a (rows l ++ [x] ++ rows r) := by
  rw [run_eq]
  rfl

end Yulang.RecursiveColumns
