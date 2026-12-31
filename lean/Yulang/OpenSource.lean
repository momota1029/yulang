import Yulang.OpenWitness
import Yulang.OpenSearch

/-!
# A typing witness for the closed required-field expression core

Only existence is queried, not a fixed result, a principal scheme or a
typing in a supplied environment. The search may be inconclusive, but
acceptance and rejection both refer to the declarative Typing relation.
-/

namespace Yulang.OpenGraph.Witness

open Inference SignedStructural ConstraintNormalForm
open Search (Result visit)

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K

def Valid (c : Closed) : Result T → Prop
  | .found x => ∃ ρ, ρ (Fin.last c.locals) = (x, []) ∧ All M ρ c.pack
  | .unsat => ¬ ∃ ρ, All M ρ c.pack
  | .residual => TypeConstraintGraph.completeFragment (problem c) ≠ true

def tryClause (d : Nat) (K : Type) [DecidableEq K] (c : Closed) : Result (Ty d K) :=
  let s := pack (problem c)
  let r := empty d K (n := c.locals + 1)
  let out := Fin.last c.locals
  match s.solve r (pack_flat _) with
  | .solved v => .found (v out)
  | .unsat => .unsat
  | .residual v =>
    let w := cache (propose r v s) s.bounds
    if s.check r w then .found (w out) else .residual

theorem clause_valid (d : Nat) (K : Type) [DecidableEq K] (c : Closed) :
    Valid c (tryClause d K c) := by
  have ok := Plan.solve_valid (empty d K) (pack (problem c)) (pack_flat _)
  unfold tryClause
  dsimp only
  split <;> rename_i h <;> rw [h] at ok
  · exact ⟨_, rfl, (plan_exact c _).mp ok.1⟩
  · rintro ⟨ρ, sat⟩
    obtain ⟨v, clean⟩ := erase_rows _ ρ sat
    exact ok ⟨v, (plan_exact _ _).mpr clean⟩
  · split
    · rename_i hit
      exact ⟨_, rfl, (plan_exact c _).mp ((Plan.check_exact _ _ _).mp hit)⟩
    · exact ok.2.2

def formula (e : Expr) := principal ([] : SchemeEnv Empty) e

/-- The historical generator has no optional-field rule. -/
def infer (d : Nat) (K : Type) [DecidableEq K] (e : Expr) : Result (Ty d K) :=
  if e.requiredFieldsOnly then visit (formula e) (tryClause d K) else .residual

variable [DecidableEq K]

theorem found (e : Expr) (x : T) (hit : infer d K e = .found x) :
    Typing M [] e (x, []) := by
  unfold infer at hit
  split at hit
  · obtain ⟨c, mem, yes⟩ := Search.visit_found _ _ _ hit
    have ok := clause_valid d K c
    rw [yes] at ok
    exact (closed_source_exact M e _).mpr ⟨c, mem, ok⟩
  · contradiction

theorem rejected (e : Expr) (hit : infer d K e = .unsat) :
    ¬ ∃ result, Typing M [] e result := by
  unfold infer at hit
  split at hit
  · rintro ⟨result, typing⟩
    obtain ⟨c, mem, ρ, _, sat⟩ := (closed_source_exact M e _).mp typing
    have no := (Search.visit_unsat _ _).mp hit c mem
    have ok := clause_valid d K c
    rw [no] at ok
    exact ok ⟨ρ, sat⟩
  · contradiction

def Complete (e : Expr) : Prop :=
  e.requiredFieldsOnly = true ∧ ∀ c ∈ normalise (formula e),
    TypeConstraintGraph.completeFragment (problem c) = true

theorem decisive (e : Expr) (ok : Complete e) : infer d K e ≠ .residual := by
  rw [infer, ite_eq_left ok.1]
  intro hit
  obtain ⟨c, mem, pending⟩ := Search.visit_residual _ _ hit
  have sound := clause_valid d K c
  rw [pending] at sound
  exact sound (ok.2 c mem)

theorem existence_iff (e : Expr) (ok : Complete e) :
    (∃ x, infer d K e = .found x) ↔ ∃ result, Typing M [] e result := by
  constructor
  · rintro ⟨x, foundIt⟩
    exact ⟨_, found e x foundIt⟩
  · intro typed
    cases h : infer d K e with
    | found x => exact ⟨x, rfl⟩
    | unsat => exact False.elim (rejected e h typed)
    | residual => exact False.elim (decisive e ok h)

end Yulang.OpenGraph.Witness
