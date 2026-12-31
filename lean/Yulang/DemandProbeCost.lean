import Yulang.DemandProbeBounds

/-!
# Bounding atomic predicate visits in the symbolic probe

Count one visit even for an erased lower test. An actual structural
comparison may itself traverse two large types. Building the input
circuit, selecting anchors and solving an undecided batch are separate.
-/

namespace Yulang.Demand

namespace Circuit
variable {α : Type}

/-- Follow exactly the Boolean short circuits of eval. -/
def measure (test : α → Bool) : Circuit α → Bool × Nat
  | .yes => (true, 0)
  | .no => (false, 0)
  | .atom a => (test a, 1)
  | .both p q =>
    let (x, n) := p.measure test
    if x then
      let (y, m) := q.measure test
      (y, n+m)
    else (false, n)
  | .either p q =>
    let (x, n) := p.measure test
    if x then (true, n) else
      let (y, m) := q.measure test
      (y, n+m)

theorem measure_exact (test : α → Bool) (p : Circuit α) :
    (p.measure test).1 = p.eval test ∧ (p.measure test).2 ≤ p.atomCount := by
  induction p with
  | yes | no | atom => exact ⟨rfl, Nat.le_refl _⟩
  | both p q hp hq | either p q hp hq =>
    simp only [measure, eval, atomCount, ← hp.1, ← hq.1]
    cases h : (p.measure test).1 <;> simp <;> omega

end Circuit

namespace Symbolic

open Inference (Comp)
open SignedStructural

variable {d : Nat} {K : Type}
local notation "C" => Comp (model d K)
local notation "B" => Bound Unit C

private def tries (p : Circuit B) (f : C → B → Bool) (a : C) (other : Option C) : Bool × Nat :=
  let (ok, n) := p.measure (f a)
  if ok then (true, n) else
    match other with
    | none => (false, n)
    | some b =>
      let (y, m) := p.measure (f b)
      (y, n+m)

private theorem tries_exact (p : Circuit B) (f : C → B → Bool) (a : C) (other : Option C) :
    (tries p f a other).1 = (p.eval (f a) || other.any (fun b => p.eval (f b))) ∧
      (tries p f a other).2 ≤ 2 * p.atomCount := by
  have ha := Circuit.measure_exact (f a) p
  cases other with
  | none =>
    simp only [tries, ← ha.1]
    cases (p.measure (f a)).1 <;> simp [Option.any] <;> omega
  | some b =>
    have hb := Circuit.measure_exact (f b) p
    simp only [tries, Option.any, ← ha.1, ← hb.1]
    cases (p.measure (f a)).1 <;> simp <;> omega

variable [DecidableEq K]

def survey (p : Circuit B) : Option Bool × Nat :=
  match anchors p with
  | none => (none, 0)
  | some (a, other) =>
    let (ok, n) := tries p test a other
    if ok then (some true, n) else
      let (possible, m) := tries p relaxed a other
      (if possible then none else some false, n+m)

theorem survey_exact (p : Circuit B) :
    (survey p).1 = probe p ∧ (survey p).2 ≤ 4 * p.atomCount := by
  unfold survey probe
  cases anchors p with
  | none => simp
  | some pair =>
    obtain ⟨a, b⟩ := pair
    have t := tries_exact p test a b
    have u := tries_exact p relaxed a b
    simp only [← t.1, ← u.1]
    cases (tries p test a b).1 <;> simp <;> omega

end Symbolic
end Yulang.Demand
