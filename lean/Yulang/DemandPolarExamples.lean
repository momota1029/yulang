import Yulang.DemandDagComplete
import Yulang.StructuralFocusSkew
import Yulang.DemandPolarTight

/-! # Boundaries of the syntactic and polarity conditions -/
namespace Yulang.Demand.Interface.Dag.PolarExamples

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev T := Ty 1 Nat
private abbrev C := Comp M
private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .str⟩
private def ask (t : T) : Plan C := .require 0 (t, [])
private def int : T := .base .int
private def str : T := .base .str
private def both : T := .union int str
private def zero : Symbolic.Limits := ⟨0, some 0⟩

-- The resumption is still callable below a let. The extra binder
-- changes the index of the resumption from one to two.
private def body : E :=
  .handler () (.pair (.var 0) (.var 0)) (.var 0)
    (.letE (.lit .str) (.app (.var 2) (.var 0)))
private def left := ask (.arrow both [] (.pair .top .top) [])
private def right := ask (.arrow int [] (.pair int int) [])

private theorem body_ok : Supported [] body :=
  .handler (.pair (.var rfl) (.var rfl)) (.var rfl)
    (.letE .lit (.resume rfl (.var rfl)))

example : Signatures sig body := by simp [Signatures, body, sig, Polar]

example : ∃ ans, (∀ limit, attempt sig limit (.lam body) [] (.joint left right) = some ans) ∧
    (ans = true ↔ Shared sig [] (.lam body) (.joint left right)) := by
  apply fragment_attempt body_ok (by intro i; cases i <;> simp [body])
  · simp [Matches]
  · simp [left, right, ask, PolarUses, Plan.require, PolarUse, Negative, both, int, str, Polar]

#guard attempt sig zero (.lam body) [] left == some true
#guard attempt sig zero (.lam body) [] right == some true
#guard attempt sig zero (.lam body) [] (.joint left right) == some false

-- Known captures and outer uses are independent of the bound slot.
example : Supported [none, some (int, [])] (.pair (.var 0) (.var 2) : E) :=
  .pair (.var rfl) (.var rfl)

example : PolarUses [some (int, [])] (Plan.require 1 (both, [])) := by
  rw [require_polar_iff]
  exact ⟨_, rfl⟩

example : ¬PolarUses [none] (Plan.require 1 (int, [])) := by
  simp [require_polar_iff, PolarUse]

example : ¬PolarUses [] (.fork fun _ => left) := by simp [PolarUses]
example : ¬PolarUses [] (ask both) := by
  simp [ask, require_polar_iff, PolarUse, Negative, both, Polar]

-- A negative input requirement and a positive response suffice at a
-- request. The same signature need not work in the opposite direction.
private def directed : Unit → Signature M Nat :=
  fun _ => ⟨7, [], .inter int str, both⟩
example : Signatures directed (.request () (.var 0)) := by
  simp [Signatures, directed, both, int, str, Polar]
example : ¬Signatures directed body := by simp [Signatures, directed, body, Polar]

-- Equal mixed subterms must close before a fallback can run.
private def nested (n : Nat) :=
  let z : Ty 0 Nat := .base .bool
  let a := Ty.union (.pair (Focus.Skew.target n) z) (.pair (Focus.Skew.source n) z)
  Focus.scan Focus.counted (.pair a z) (.pair a .top)

#guard (nested 8).answer && (nested 8).calls == 3 && (nested 8).searches == 0
#guard (Focus.scan Focus.counted (Ty.inter int str) int).searches == 1
#guard (Focus.scan Focus.counted (Ty.union int str) (.inter int str)).searches == 0

end Yulang.Demand.Interface.Dag.PolarExamples
