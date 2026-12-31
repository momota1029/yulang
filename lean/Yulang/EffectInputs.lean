import Std

/-!
# Two projections of ordered effect edges

Calling a function releases effects. Passing the same function as a
value also records a protected route. During projection the ordinary
graph can be rewritten without changing this second observation.
-/

namespace Yulang.UnifiedInference.EffectInputs

abbrev Edges := List Nat

structure Row where
  all : Edges
  protectedEdges : Edges

inductive Edit where
  | release (xs : Edges)
  | forward (src : Nat)
  | rewrite (new : Edges)

def Row.step (s : Row) : Edit → Row
  | .release xs => { s with all := s.all ++ xs }
  | .forward src => ⟨s.all ++ [src], s.protectedEdges ++ [src]⟩
  | .rewrite xs => { s with all := xs }

inductive View where
  | shared (n : Nat)
  | separate (xs : Edges)

structure Packed where
  all : Edges
  view : View

def Packed.read (p : Packed) : Row :=
  ⟨p.all, match p.view with
    | .shared n => p.all.take n
    | .separate xs => xs⟩

def Packed.Valid (k : Nat) (p : Packed) : Prop :=
  match p.view with
  | .shared n => n ≤ p.all.length ∧ n ≤ k
  | .separate _ => True

def Packed.step (k : Nat) (p : Packed) : Edit → Packed
  | .release xs => { p with all := p.all ++ xs }
  | .forward src =>
    let next := match p.view with
      | .shared n =>
        if n = p.all.length ∧ n < k then View.shared (n+1)
        else View.separate (p.all.take n ++ [src])
      | .separate xs => View.separate (xs ++ [src])
    ⟨p.all ++ [src], next⟩
  | .rewrite xs =>
    match p.view with
    | .shared 0 => ⟨xs, .shared 0⟩
    | .shared (n+1) => ⟨xs, .separate (p.all.take (n+1))⟩
    | .separate old => ⟨xs, .separate old⟩

theorem update {k : Nat} {p : Packed} (ok : p.Valid k) (e : Edit) :
    (p.step k e).Valid k ∧ (p.step k e).read = p.read.step e := by
  rcases p with ⟨ys, n | old⟩
  · change n ≤ ys.length ∧ n ≤ k at ok
    cases e with
    | release xs =>
      simp [Packed.step, Packed.read, Packed.Valid, Row.step,
        List.take_append_of_le_length ok.1, ok.2, show n ≤ ys.length + xs.length by omega]
    | forward src =>
      by_cases h : n = ys.length ∧ n < k
      · rcases h with ⟨rfl, lt⟩
        simp [Packed.step, Packed.read, Packed.Valid, Row.step, lt,
          show ys.length + 1 ≤ k from lt, List.take_of_length_le
            (show (ys ++ [src]).length ≤ ys.length + 1 by simp)]
      · simp [Packed.step, Packed.read, Packed.Valid, Row.step, h]
    | rewrite xs =>
      cases n <;> simp [Packed.step, Packed.read, Packed.Valid, Row.step]
  · cases e <;> simp [Packed.step, Packed.read, Packed.Valid, Row.step]

def run {S : Type} (step : S → Edit → S) (read : S → Row) (s : S) : List Edit → List Row
  | [] => [read s]
  | e :: es => read s :: run step read (step s e) es

theorem trace {k : Nat} {p : Packed} (ok : p.Valid k) (edits : List Edit) :
    run (Packed.step k) Packed.read p edits = run Row.step id p.read edits := by
  induction edits generalizing p with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨next, eq⟩ := update ok e
    rw [run, run, ih next, eq]
    rfl

theorem initial (k : Nat) (es : List Edit) :
    run (Packed.step k) Packed.read ⟨[], .shared 0⟩ es = run Row.step id ⟨[], []⟩ es :=
  trace (p := ⟨[], .shared 0⟩) (k := k) ⟨Nat.le_refl 0, Nat.zero_le k⟩ es

end Yulang.UnifiedInference.EffectInputs
