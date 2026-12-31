import Yulang.DemandResume

/-!
# Proposing computation witnesses after deterministic propagation

These probes need no certificate from the caller. From an application
with a known argument type, propose the argument and the corresponding
function type at the current result. No proposal can establish a negative
answer. The first pass always gets a chance to settle the term before
collecting further candidates.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

namespace Answer

variable {C : Type}

/-- Probe one candidate at a time, passing the remaining factors forward.
This avoids multiplying candidate counts at nested open choices. -/
def sweep : List C → Answer C → Answer C
  | [], x => x
  | _ :: _, .yes => .yes
  | _ :: _, .no => .no
  | a :: rest, .pending p => sweep rest (p.solve [a])

theorem sweep_exact (xs : List C) (x : Answer C) :
    (sweep xs x).holds ↔ x.holds := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    cases x with
    | pending p => exact (ih (p.solve [a])).trans (Plan.solve_exact ..)
    | _ => rfl

/-- The proposal generator may be expensive. Force it only on a live residual. -/
def ifPending (x : Answer C) (generate : Unit → List C) : Answer C :=
  match x with
  | .pending p => sweep (generate ()) (.pending p)
  | other => other

theorem ifPending_exact (x : Answer C) (generate : Unit → List C) :
    (x.ifPending generate).holds ↔ x.holds := by
  cases x with
  | pending => exact sweep_exact ..
  | _ => rfl

end Answer

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "C" => Comp M

/-- Accumulate proposals without checking them here. In particular the
ambient result at a let or an application may be only a useful guess.
A probe must always satisfy the actual downstream constraints. -/
def propose (s : Op → Signature M K) : Expr Op K (Fin d) → C → List C → List C
  | .app f x, c, rest =>
    let more := propose s f c (propose s x c rest)
    match principal s x with
    | none => more
    | some a => Comp.pure M (Comp.arrow M a c) :: a :: more
  | .lam e, c, rest =>
    match c.1 with
    | .arrow a r b u => (a, r) :: (b, u) :: propose s e (b, u) rest
    | _ => propose s e c rest
  | .pair x y, c, rest =>
    match c.1 with
    | .pair a b => propose s x (a, c.2) (propose s y (b, c.2) rest)
    | _ => propose s x c (propose s y c rest)
  | .letE x y, c, rest | .record _ x y, c, rest =>
    propose s x c (propose s y c rest)
  | .branch g y n, c, rest =>
    propose s g (.base .bool, c.2) (propose s y c (propose s n c rest))
  | .handler _ x y n, c, rest => propose s x c (propose s y c (propose s n c rest))
  | .request op x, c, rest =>
    ((s op).input, c.2) :: Comp.pure M (s op).output :: propose s x ((s op).input, c.2) rest
  | .boundary b x, c, rest =>
    propose s x (c.1, (inverse b).row (RowInference.signedAlgebra d K) c.2) rest
  | .field _ x, c, rest | .variant _ x, c, rest
  | .fst x, c, rest | .snd x, c, rest => propose s x c rest
  | _, _, rest => rest

end Yulang.Demand
