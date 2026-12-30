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

/-- A proposed change of representation. The location of each
uninitialized column is supplied by the writer analysis. -/
inductive Change : Layout → Layout → Type
  | same (a) : Change a a
  | empty (a b) : Change a b
  | under (k) {a b} : Change a b → Change (.unary k a) (.unary k b)
  | both {a b c d} : Change a b → Change c d → Change (.pair a c) (.pair b d)

namespace Change

private def pair {α β : Type} : Option α → Option β → Option (α × β)
  | some x, some y => some (x, y)
  | _, _ => none

/-- Reading an actual item from a column marked empty would be an error. -/
def item : {a b : Layout} → Change a b → Row a → Option (Row b)
  | _, _, .same _, v => some v
  | _, _, .empty _ _, _ => none
  | _, _, .under _ p, xs => List.mapM (item p) xs
  | _, _, .both p q, (x, y) => pair (item p x) (item q y)

/-- Retain every parent length and every untouched sibling. -/
def apply : {a b : Layout} → Change a b → Columns a → Option (Columns b)
  | _, _, .same _, v => some v
  | _, _, .empty a b, v =>
    if lengths a v = List.replicate (width a) 0 then some (pack b []) else none
  | _, _, .under _ p, (ns, cs) => (apply p cs).map fun ds => (ns, ds)
  | _, _, .both p q, (x, y) => pair (apply p x) (apply q y)

private theorem size {α β : Type} (f : α → Option β)
    (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    cases u : f x <;> cases v : xs.mapM f <;> simp [List.mapM_cons, u, v] at ok
    subst ys
    simp [ih _ v]

private theorem frame {α β γ : Type} (f : α → Option β)
    (xs : List (List α)) (k : List Nat → List β → γ) :
    (xs.flatten.mapM f).map (k (xs.map List.length)) =
      (xs.mapM (List.mapM f)).map (fun ys => k (ys.map List.length) ys.flatten) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.mapM f with
    | none => simp [List.mapM_cons, h]
    | some y =>
      specialize ih (fun ns zs => k (y.length :: ns) (y ++ zs))
      cases a : xs.flatten.mapM f <;> cases b : xs.mapM (List.mapM f) <;>
        simp [List.mapM_cons, h, a, b, size f x y h] at ih ⊢ <;> exact ih

private theorem fields {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (xs : List (α × γ)) :
    pair ((xs.map Prod.fst).mapM f) ((xs.map Prod.snd).mapM g) =
      (xs.mapM (fun x => pair (f x.1) (g x.2))).map
        (fun ys => (ys.map Prod.fst, ys.map Prod.snd)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : (xs.map Prod.fst).mapM f <;> cases b : (xs.map Prod.snd).mapM g <;>
      cases c : xs.mapM (fun v => pair (f v.1) (g v.2)) <;>
      simp only [a, b, c] at ih <;> simp [pair] at ih
    all_goals cases u : f x.1 <;> cases v : g x.2 <;>
      simp only [List.mapM_cons, List.map_cons, a, b, c, u, v] <;> simp [pair, *]

private theorem pair_map {α β γ δ : Type} (f : α → β) (g : γ → δ)
    (x : Option α) (y : Option γ) :
    pair (x.map f) (y.map g) = (pair x y).map (fun v => (f v.1, g v.2)) := by
  cases x <;> cases y <;> rfl

private theorem unchanged {α : Type} (xs : List α) :
    xs.mapM (fun x => some x) = some xs := by
  induction xs <;> simp_all [List.mapM_cons]

/-- Column completion and per-row checking agree on success, failure
and all of the resulting lanes, at arbitrary nesting depth. -/
theorem correct {a b : Layout} (p : Change a b) (xs : List (Row a)) :
    apply p (pack a xs) = (xs.mapM (item p)).map (pack b) := by
  induction p with
  | same a =>
    have eq : item (.same a) = (fun x => some x) := rfl
    rw [eq, unchanged]
    rfl
  | empty a b =>
    cases xs <;> simp [apply, zero_iff, List.mapM_cons, item]
  | @under k a b p ih =>
    change Option.map (fun ds => (List.map List.length xs, ds))
      (apply p (pack a (List.flatten xs))) = _
    rw [ih, Option.map_map]
    exact frame (item p) xs (fun ns zs => (ns, pack b zs))
  | @both a b c d p q ih jh =>
    change pair (apply p (pack a (xs.map Prod.fst))) (apply q (pack c (xs.map Prod.snd))) = _
    rw [ih, jh, pair_map]
    erw [fields (item p) (item q) xs, Option.map_map]
    rfl

theorem exact {a b : Layout} (p : Change a b) (xs : List (Row a)) (ys : List (Row b)) :
    apply p (pack a xs) = some (pack b ys) ↔ xs.mapM (item p) = some ys := by
  rw [correct]
  cases h : xs.mapM (item p) with
  | none => simp
  | some zs =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨RecursiveColumns.pack_injective b _ _, congrArg (pack b)⟩

end Change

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

-- A return slot has a layout before its first write. Its initial
-- contents give no length information about a completed call.
namespace Returned

open RecursiveColumns (Trace run rows run_eq)

variable {a : Layout}

theorem first (p : Trace a) :
    (lengths a (run (.call p))).head? = some (rows p).length := by
  rw [run_eq]
  obtain ⟨tail, h⟩ := outer a (rows (.call p))
  rw [h]
  rfl

theorem empty_iff (p : Trace a) :
    (lengths a (run (.call p))).head? = some 0 ↔ rows p = [] := by
  simp [first]

theorem every_iff (possible : Trace a → Prop) :
    (∀ p, possible p → (lengths a (run (.call p))).head? = some 0) ↔
    ∀ p, possible p → Silent (rows p) := by
  simp only [empty_iff, silent_iff]

theorem emitted (l r : Trace a) (x : Row a) :
    (lengths a (run (.call (.concat (.concat l (.emit x)) r)))).head? ≠ some 0 := by
  simp [first, RecursiveColumns.rows]

end Returned

end Yulang.EmptyColumns
