import Yulang.BoundaryElision

/-!
One possible operation at a time. A profile describes a computation with
one callback parameter. Paths ending at an invocation are measured up to
the callback entry, all other paths to their deepest evaluator frame.
A closure value and the cost of entering its body are separate.
-/
namespace Yulang.DirectCalls

structure Bound where
  sends : Bool
  depth : Nat

structure Profile where
  own : Bound
  invoke : Option Nat

def Bound.join (a b : Bound) : Bound :=
  ⟨a.sends || b.sends, max a.depth b.depth⟩

def Profile.run (p : Profile) (arg : Bound) : Bound :=
  match p.invoke with
  | none => p.own
  | some d => p.own.join ⟨arg.sends, d + arg.depth⟩

def Profile.join (p q : Profile) : Profile :=
  ⟨p.own.join q.own, match p.invoke, q.invoke with
    | some a, some b => some (max a b)
    | a, none | none, a => a⟩

def Profile.enter (p : Profile) : Profile :=
  ⟨⟨p.own.sends, p.own.depth + 1⟩, p.invoke.map (· + 1)⟩

def Profile.plug (p q : Profile) : Profile :=
  ⟨p.run q.own, p.invoke.bind fun d => q.invoke.map (d + ·)⟩

theorem join_run (p q : Profile) (a : Bound) :
    (p.join q).run a = (p.run a).join (q.run a) := by
  obtain ⟨x, _ | i⟩ := p
  all_goals obtain ⟨y, _ | j⟩ := q
  all_goals simp [Profile.join, Profile.run, Bound.join,
    Bool.or_comm, Bool.or_left_comm] <;> omega

theorem enter_run (p : Profile) (a : Bound) :
    p.enter.run a = ⟨(p.run a).sends, (p.run a).depth + 1⟩ := by
  obtain ⟨x, _ | i⟩ := p
  all_goals simp [Profile.enter, Profile.run, Bound.join] <;> omega

-- Forwarding to another receiver composes summaries without unfolding bodies.
theorem plug_run (p q : Profile) (a : Bound) :
    (p.plug q).run a = p.run (q.run a) := by
  obtain ⟨x, _ | i⟩ := p
  all_goals obtain ⟨y, _ | j⟩ := q
  all_goals simp [Profile.plug, Profile.run, Bound.join, Bool.or_assoc] <;> omega

-- Model the three strict subcomputations of an application. The supplier's
-- *evaluation* is mandatory even when the receiver ignores its argument.
def app (fn arg body : Profile) : Profile := ((fn.join arg).join body).enter

def Safe (limit : Nat) (b : Bound) := b.sends = false ∧ b.depth ≤ limit

theorem direct_app (f x p q : Profile) (a : Bound) (limit : Nat) :
    Safe (limit + 1) ((app f x (p.plug q)).run a) ↔
    Safe limit (f.run a) ∧ Safe limit (x.run a) ∧ Safe limit (p.run (q.run a)) := by
  simp [app, enter_run, join_run, plug_run, Safe, Bound.join, Nat.max_le]
  grind

-- The runtime uses saturating bytes for depths. Truncation commutes
-- with both profile operations and preserves the 32-frame admission test.
theorem depth_cap (x y : Nat) :
    min 255 (min 255 x + min 255 y) = min 255 (x + y) ∧
    max (min 255 x) (min 255 y) = min 255 (max x y) ∧
    (min 255 x ≤ 32 ↔ x ≤ 32) := by omega

-- Sparse captured slots with a dense prefix of strict bindings. The
-- evaluator may borrow the prefix until a closure needs its live slots.
variable {A : Type}
abbrev Slots (A : Type) := List (Nat × A)

def read (i : Nat) : Slots A → Option A
  | [] => none
  | (j,v) :: xs => if i = j then some v else read i xs

def shift (xs : Slots A) := xs.map fun (i,v) => (i + 1,v)

def materialize (base : Slots A) : List A → Slots A
  | [] => base
  | v :: vs => (0,v) :: shift (materialize base vs)

def borrowed (base : Slots A) : List A → Nat → Option A
  | [], i => read i base
  | v :: _, 0 => some v
  | _ :: vs, i + 1 => borrowed base vs i

theorem read_shift (i : Nat) (xs : Slots A) : read (i + 1) (shift xs) = read i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    simp [shift, read] at ih ⊢
    rw [ih]

theorem borrowed_eq (base : Slots A) (vs : List A) (i : Nat) :
    borrowed base vs i = read i (materialize base vs) := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [borrowed, materialize, read, read_shift, ih]

def capture (live : List Nat) (get : Nat → Option A) : Slots A :=
  live.filterMap fun i => (get i).map (i, ·)

theorem capture_eq (base : Slots A) (vs : List A) (live : List Nat) :
    capture live (borrowed base vs) =
      capture live (fun i => read i (materialize base vs)) := by
  rw [show borrowed base vs = _ from funext (borrowed_eq base vs)]

end Yulang.DirectCalls
