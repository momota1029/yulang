import Yulang.RecursiveColumns

/-!
# Specializing the row layout of a generalized empty input (§4b.1)

An empty source and a source with one empty payload are distinct. A
layout may introduce extra lanes for nested rows, options and products.
Here a primary lane counts the outer items even when a payload occupies
no child rows. The length of every lane is zero precisely on empty input.

The source eligibility flag and the layout of the checked callback are
inputs. This does not choose a dictionary, change the type of a fixed
sequence, or prove the extraction of a layout from Rust's type graph.
-/
namespace Yulang.EmptyColumns

open PacketLayouts (Layout)
open RecursiveColumns (Row Columns pack)

def width : Layout → Nat
  | .leaf => 1
  | .unary _ a => width a + 1
  | .pair a b => width a + width b

/-- The lengths, in register order, including the length or tag lane of
every unary frame. A leaf represents one scalar or marker lane. -/
def lengths : (a : Layout) → Columns a → List Nat
  | .leaf, xs => [(xs : List Nat).length]
  | .unary _ a, xs =>
      let v : List Nat × Columns a := xs
      v.1.length :: lengths a v.2
  | .pair a b, xs =>
      let v : Columns a × Columns b := xs
      lengths a v.1 ++ lengths b v.2

theorem outer (a : Layout) (xs : List (Row a)) :
    ∃ rest, lengths a (pack a xs) = xs.length :: rest := by
  induction a with
  | leaf => exact ⟨[], rfl⟩
  | unary k a ih =>
    simp [lengths, pack, Row]
    exact List.length_map _
  | pair a b ih jh =>
    obtain ⟨rest, h⟩ := ih ((xs : List (Row a × Row b)).map Prod.fst)
    simp [pack, lengths, Row, h]
    exact List.length_map _

theorem allocation (a : Layout) :
    lengths a (pack a []) = List.replicate (width a) 0 := by
  induction a with
  | leaf => rfl
  | unary k a ih => simp [lengths, pack, width, Row, List.replicate_succ, ih]
  | pair a b ih jh => simp [lengths, pack, width, Row, ih, jh]

theorem zero_iff (a : Layout) (xs : List (Row a)) :
    lengths a (pack a xs) = List.replicate (width a) 0 ↔ xs = [] := by
  constructor
  · intro eq
    obtain ⟨rest, left⟩ := outer a xs
    obtain ⟨tail, right⟩ := outer a []
    rw [left, ← allocation, right] at eq
    exact List.length_eq_zero_iff.mp (List.cons.inj eq).1
  · rintro rfl
    exact allocation _

/-- The property ranges over effects as well as pure callbacks. -/
def Silent {α : Type} (xs : List α) : Prop :=
  ∀ (m : Type → Type) [Monad m] (State : Type) (step : State → α → m State) (s : State),
    xs.foldlM step s = pure s

theorem count {α : Type} (xs : List α) (s : Nat) :
    xs.foldlM (m := Id) (fun n _ => pure (n+1)) s = s + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change xs.foldlM (m := Id) (fun n _ => pure (n+1)) (s+1) = s + (xs.length+1)
    rw [ih]
    change s+1+xs.length = s+(xs.length+1)
    omega

theorem silent_iff {α : Type} (xs : List α) : Silent xs ↔ xs = [] := by
  constructor
  · intro h
    have eq := h Id Nat (fun n _ => pure (n+1)) 0
    rw [count] at eq
    change 0 + xs.length = 0 at eq
    simpa using eq
  · rintro rfl m _ State step s
    rfl

/-- The callback and even its input type may change at the next use. -/
theorem reinstantiate (a b : Layout) (xs : List (Row a))
    (zero : lengths a (pack a xs) = List.replicate (width a) 0)
    (m : Type → Type) [Monad m] (State : Type)
    (left : State → Row a → m State) (right : State → Row b → m State) (s : State) :
    xs.foldlM left s = [].foldlM right s := by
  rw [(zero_iff a xs).mp zero]
  rfl

namespace Replay

def check (eligible : Bool) (a : Layout) (slots : List Nat) : Bool :=
  eligible && slots == List.replicate (width a) 0

theorem check_iff (eligible : Bool) (a : Layout) (slots : List Nat) :
    check eligible a slots = true ↔ eligible = true ∧ slots = lengths a (pack a []) := by
  simp [check, allocation]

theorem packed_iff (eligible : Bool) (a : Layout) (xs : List (Row a)) :
    check eligible a (lengths a (pack a xs)) = true ↔ eligible = true ∧ Silent xs := by
  rw [check_iff, allocation, zero_iff, silent_iff]

end Replay
end Yulang.EmptyColumns
