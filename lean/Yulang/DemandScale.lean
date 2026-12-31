import Yulang.DemandFactors
import Yulang.DemandResolve

/-!
# Independent alternatives followed by an incompatible field

Both alternatives are genuinely possible. The last component needs an
integer, so its string literal rules out every combination.
-/

namespace Yulang.Demand.Scale

open RecursiveEffects SignedStructural

abbrev E := Expr Empty Nat (Fin 0)
abbrev T := Ty 0 Nat
abbrev C := Inference.Comp (model 0 Nat)
def sig : Empty → Signature (model 0 Nat) Nat := Empty.elim

def item : E := .variant 1 (.lit .int)
def target : T := .union (.variant 1 (.base .int)) (.variant 1 .top)

def items (last : E) : Nat → E
  | 0 => last
  | n + 1 => .pair item (items last n)

def goal : Nat → T
  | 0 => .base .int
  | n + 1 => .pair target (goal n)

def chain (last : E) (n : Nat) : Plan C :=
  compile sig .full (items last n) [] (goal n, [])

private def unitPlan : Plan C := compile sig .full item [] (target, [])

private theorem bad : chain (.lit .str) 0 = .no := by
  change Plan.guard (checkComp ((.base .str, []) : C) (.base .int, [])) = _
  have neq : ¬ Subtype (.base .str : T) (.base .int) := by
    intro h
    cases StructuralDecisions.Comparison.complete (leRow := @RowLe 0 Nat)
      (fun h k o mem => k o (h o mem)) h with
    | record src => cases src
  have fail : checkComp ((.base .str, []) : C) (.base .int, []) = false :=
    Bool.eq_false_iff.mpr (fun h => neq ((checkComp_iff ..).mp h).1)
  rw [fail]
  rfl

private theorem first : unitPlan = .fork (fun _ => .done []) := by
  unfold unitPlan target item
  rw [compile, compileWith]
  erw [chooseTag]
  congr 1
  funext b
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, chooseTag, compileWith]
  · have ok : checkComp ((.base .int, []) : C) (.top, []) = true :=
      (checkComp_iff ..).mpr ⟨.top _, row_refl _⟩
    change Plan.guard (checkComp ((.base .int, []) : C) (.top, [])) = _
    rw [ok]; rfl
  · have ok : checkComp ((.base .int, []) : C) (.base .int, []) = true :=
      (checkComp_iff ..).mpr ⟨.refl _, row_refl _⟩
    change Plan.guard (checkComp ((.base .int, []) : C) (.base .int, [])) = _
    rw [ok]; rfl

private theorem shape (n : Nat) :
    chain (.lit .str) n = Plan.repeatBeforeFailure unitPlan n := by
  induction n with
  | zero => exact bad
  | succ n ih =>
    change Plan.joint unitPlan (chain (.lit .str) n) = _
    rw [ih, Plan.repeatBeforeFailure]

theorem linear_visits (n : Nat) :
    (chain (.lit .str) n).combinations = 2 ^ n ∧
      (chain (.lit .str) n).survey = (.no, n + 1) := by
  rw [shape, first]
  exact Plan.late_failure _ n rfl rfl

theorem rejected (n : Nat) :
    ¬ Typing (model 0 Nat) (rowView 0 Nat) sig [] (items (.lit .str) n) (goal n, []) := by
  have failure : resolve sig .full (items (.lit .str) n) (goal n, []) [] = .no := by
    exact (Plan.survey_exact (chain (.lit .str) n)).1.symm.trans
      (congrArg Prod.fst (linear_visits n).2)
  rw [← resolve_exact sig .full _ _ [], failure]
  exact id

end Yulang.Demand.Scale
