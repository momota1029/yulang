import Yulang.PacketLayouts

/-!
# Instantiating a returned packet at a call (§3.4, §6.5)

A projected output can name one or more formal arguments. Substitute
their actual layouts and require agreement for every possible origin.
The contract below ranges over *all* samples of each argument's layout.
This includes a fully populated row, even if the current value is absent.
A choice of origins can be repeated and nested beneath frames and pairs.

Layouts are those of PacketLayouts. A pair here represents a product of
two given components. The correspondence with labels and wider products,
the bound on expansion, collection of origins and translation to VM slots
are outside the model. The environment is total on the referenced inputs.
-/
namespace Yulang.ReturnedLayouts

open PacketLayouts

inductive Plan where
  | fixed (row : Layout)
  | input (index : Nat)
  | frame (kind : Frame) (item : Plan)
  | pair (left right : Plan)
  | either (left right : Plan)
  deriving Repr

def full : Layout → Sample
  | .leaf => .scalar
  | .unary f x => .unary f (full x)
  | .pair x y => .pair (full x) (full y)

theorem full_iff (x y : Layout) : fits (full x) y = true ↔ x = y := by
  induction x generalizing y with
  | leaf => cases y <;> simp [fits, full]
  | unary _ _ ih => cases y <;> simp [fits, full, ih]
  | pair _ _ ih jh => cases y <;> simp [fits, full, ih, jh]

def agree (left right : Option Layout) : Option Layout :=
  if left = right then left else none

theorem agree_iff (left right : Option Layout) (t : Layout) :
    agree left right = some t ↔ left = some t ∧ right = some t := by
  unfold agree
  split <;> grind

def plan (args : Nat → Layout) : Plan → Option Layout
  | .fixed row => some row
  | .input index => some (args index)
  | .frame f item => (plan args item).map (.unary f)
  | .pair l r => return .pair (← plan args l) (← plan args r)
  | .either l r => agree (plan args l) (plan args r)

def emits (args : Nat → Layout) : Plan → Sample → Prop
  | .fixed row, s => fits s row = true
  | .input index, s => fits s (args index) = true
  | .frame f p, s => ∃ x, s = .unary f x ∧ (x = .hole ∨ emits args p x)
  | .pair l r, s => ∃ x y, s = .pair x y ∧ emits args l x ∧ emits args r y
  | .either l r, s => emits args l s ∨ emits args r s

variable (args : Nat → Layout)

theorem possible (p : Plan) : ∃ s, emits args p s := by
  induction p with
  | fixed a => exact ⟨full a, (full_iff _ _).mpr rfl⟩
  | input i => exact ⟨full (args i), (full_iff _ _).mpr rfl⟩
  | frame f _ _ => exact ⟨.unary f .hole, _, rfl, Or.inl rfl⟩
  | pair _ _ ih jh =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := jh
    exact ⟨.pair x y, x, y, rfl, hx, hy⟩
  | either _ _ ih _ =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, Or.inl hx⟩

def covers (p : Plan) (t : Layout) := ∀ s, emits args p s → fits s t = true

theorem frame_iff (f : Frame) (p : Plan) (t : Layout) :
    covers args (.frame f p) t ↔ ∃ a, t = .unary f a ∧ covers args p a := by
  constructor
  · intro h
    have h0 := h (.unary f .hole) ⟨_, rfl, Or.inl rfl⟩
    cases t <;> simp [fits] at h0
    subst_vars
    exact ⟨_, rfl, fun s hs => by simpa [fits] using h (.unary _ s) ⟨_, rfl, Or.inr hs⟩⟩
  · rintro ⟨a, rfl, h⟩ _ ⟨s, rfl, rfl | hs⟩
    · simp [fits]
    · simp [fits, h s hs]

theorem pair_iff (p q : Plan) (t : Layout) :
    covers args (.pair p q) t ↔ ∃ a b, t = .pair a b ∧ covers args p a ∧ covers args q b := by
  obtain ⟨x, hx⟩ := possible args p
  obtain ⟨y, hy⟩ := possible args q
  constructor
  · intro h
    have h0 := h (.pair x y) ⟨x, y, rfl, hx, hy⟩
    cases t <;> simp [fits] at h0
    refine ⟨_, _, rfl, ?_, ?_⟩
    · intro s hs
      exact (Bool.and_eq_true_iff.mp (h (.pair s y) ⟨_, _, rfl, hs, hy⟩)).1
    · intro s hs
      exact (Bool.and_eq_true_iff.mp (h (.pair x s) ⟨_, _, rfl, hx, hs⟩)).2
  · rintro ⟨a, b, rfl, h, k⟩ _ ⟨u, v, rfl, hu, hv⟩
    simp [fits, h u hu, k v hv]

theorem exact (p : Plan) (t : Layout) : plan args p = some t ↔ covers args p t := by
  induction p generalizing t with
  | fixed a =>
    simp only [plan, Option.some.injEq, covers, emits]
    exact ⟨fun h => h ▸ fun _ x => x, fun h => (full_iff _ _).mp (h _ ((full_iff a a).mpr rfl))⟩
  | input i =>
    simp only [plan, Option.some.injEq, covers, emits]
    exact ⟨fun h => h ▸ fun _ x => x, fun h => (full_iff _ _).mp (h _ ((full_iff _ _).mpr rfl))⟩
  | frame f p ih =>
    simp only [plan, Option.map_eq_some_iff, frame_iff, ih]
    constructor
    · rintro ⟨a, h, k⟩
      exact ⟨a, k.symm, h⟩
    · rintro ⟨a, h, k⟩
      exact ⟨a, k, h.symm⟩
  | pair p q ih jh =>
    rw [pair_iff]
    simp only [← ih, ← jh]
    cases hp : plan args p <;> cases hq : plan args q <;> simp [plan, hp, hq, eq_comm]
  | either p q ih jh =>
    simp only [plan, agree_iff, ih, jh, covers, emits]
    exact ⟨fun ⟨h, k⟩ s e => e.elim (h s) (k s),
      fun h => ⟨fun s e => h s (.inl e), fun s e => h s (.inr e)⟩⟩

theorem fallback_iff (p : Plan) : plan args p = none ↔ ¬ ∃ t, covers args p t := by
  simp only [← exact]
  cases plan args p <;> simp

def substitute (next : Nat → Plan) : Plan → Plan
  | .fixed t => .fixed t
  | .input i => next i
  | .frame f p => .frame f (substitute next p)
  | .pair p q => .pair (substitute next p) (substitute next q)
  | .either p q => .either (substitute next p) (substitute next q)

/-- A call which forwards selected, reordered or structured arguments may
use the callee's plan after substitution without changing the result. -/
theorem compose (next : Nat → Plan) (other : Nat → Layout)
    (h : ∀ i, plan args (next i) = some (other i)) (p : Plan) :
    plan args (substitute next p) = plan other p := by
  induction p <;> simp_all [plan, substitute]

def times (next : Nat → Plan) (p : Plan) : Nat → Plan
  | 0 => p
  | n+1 => substitute next (times next p n)

theorem reuse (next : Nat → Plan) (p : Plan) (t : Layout)
    (same : ∀ i, plan args (next i) = some (args i))
    (ok : plan args p = some t) (n : Nat) :
    covers args (times next p n) t := by
  rw [← exact]
  induction n with
  | zero => exact ok
  | succ n ih => rw [times, compose args next args same, ih]

def inputs : Plan → List Nat
  | .fixed _ => []
  | .input i => [i]
  | .frame _ p => inputs p
  | .pair p q | .either p q => inputs p ++ inputs q

/-- Extending a partially applied function with more arguments can never
affect a plan which depends only on arguments already supplied. -/
theorem independent (p : Plan) (other : Nat → Layout)
    (h : ∀ i ∈ inputs p, args i = other i) : plan args p = plan other p := by
  induction p with
  | fixed => rfl
  | input i => simp [plan, h i (by simp [inputs])]
  | frame _ _ ih => simp [plan, ih h]
  | pair _ _ ih jh | either _ _ ih jh =>
    simp only [inputs, List.mem_append, or_imp, forall_and] at h
    simp [plan, ih h.1, jh h.2]

namespace Replay

def lookup (xs : List Layout) (i : Nat) : Layout := xs[i]?.getD .leaf

def check (xs : List Layout) (p : Plan) (actual : Option Layout) : Bool :=
  (inputs p).all (· < xs.length) && decide (plan (lookup xs) p = actual)

theorem sound (xs : List Layout) (p : Plan) (t : Layout)
    (h : check xs p (some t) = true) (agreeing : ∀ i < xs.length, args i = lookup xs i) :
    covers args p t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← exact, independent args p (lookup xs) (fun i hi => agreeing i (h.1 i hi))]
  exact h.2

theorem fallback (xs : List Layout) (p : Plan)
    (h : check xs p none = true) (agreeing : ∀ i < xs.length, args i = lookup xs i) :
    ¬ ∃ t, covers args p t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← fallback_iff, independent args p (lookup xs) (fun i hi => agreeing i (h.1 i hi))]
  exact h.2

end Replay

end Yulang.ReturnedLayouts
