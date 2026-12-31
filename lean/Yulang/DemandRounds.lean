import Yulang.DemandResolve
import Yulang.DemandFactors

/-!
# When can a pool be split into singleton rounds?

The condition is local to each outermost need. It allows arbitrarily
many different witnesses in different factors. Nested choices are safe
if a success inside one need can always be achieved with one candidate.
For unrestricted plans, one final joint pass suffices to recover exact
equality with joint search, reusing the earlier work.
-/

namespace Yulang.Demand

variable {C : Type}

namespace Plan

def single : Plan C → Prop
  | .no | .done _ => True
  | .joint p q => p.single ∧ q.single
  | .fork f => (f true).single ∧ (f false).single
  | .need f => ∀ xs, (need f).trial xs = true →
      ∃ a ∈ xs, (need f).trial [a] = true

def shallow : Plan C → Prop
  | .no | .done _ => True
  | .joint p q => p.shallow ∧ q.shallow
  | .fork f => (f true).shallow ∧ (f false).shallow
  | .need f => ∀ a, (f a).finite

private theorem finite_trial (p : Plan C) (h : p.finite) (xs ys : List C) :
    p.trial xs = p.trial ys := by
  induction p with
  | no | done => rfl
  | need => contradiction
  | joint p q hp hq => rw [trial, trial, hp h.1, hq h.2]
  | fork f ih => rw [trial, trial, ih true h.1, ih false h.2]

theorem shallow_single (p : Plan C) (h : p.shallow) : p.single := by
  induction p with
  | no | done => trivial
  | joint p q hp hq => exact ⟨hp h.1, hq h.2⟩
  | fork f ih => exact ⟨ih true h.1, ih false h.2⟩
  | need f =>
    intro xs found
    rw [trial, List.any_eq_true] at found
    obtain ⟨a, mem, ok⟩ := found
    exact ⟨a, mem, by simpa [trial] using (finite_trial (f a) (h a) xs [a]).symm.trans ok⟩

private theorem split_trial (f : C → Plan C) (h : (need f).single) (xs ys : List C) :
    (need f).trial (xs ++ ys) = ((need f).trial xs || (need f).trial ys) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  constructor
  · intro found
    obtain ⟨a, mem, ok⟩ := h _ found
    rcases List.mem_append.mp mem with left | right
    · exact .inl (trial_mono (by simpa) _ ok)
    · exact .inr (trial_mono (by simpa) _ ok)
  · exact Or.rec (trial_mono (List.subset_append_left xs ys) _)
      (trial_mono (List.subset_append_right xs ys) _)

theorem resume_append (p : Plan C) (h : p.single) (xs ys : List C) :
    (p.solve xs).resume ys = p.solve (xs ++ ys) := by
  induction p with
  | no => rfl
  | done t => cases t <;> rfl
  | joint p q hp hq => rw [solve, Answer.resume_joint, hp h.1, hq h.2, solve]
  | fork f ih => rw [solve, Answer.resume_either, ih true h.1, ih false h.2, solve]
  | need f =>
    rw [solve, solve, split_trial f h]
    cases (need f).trial xs <;> simp [Answer.resume, solve]

end Plan

namespace Answer

theorem resume_resume {xs ys : List C} (grow : xs ⊆ ys) (a : Answer C) :
    (a.resume xs).resume ys = a.resume ys := by
  cases a with
  | pending p => exact resume_solve grow p
  | _ => rfl

private theorem sweep_cons (a : C) (xs : List C) (x : Answer C) :
    sweep (a :: xs) x = sweep xs (x.resume [a]) := by
  cases x <;> cases xs <;> rfl

theorem sweep_resume {xs ys : List C} (grow : xs ⊆ ys) (x : Answer C) :
    (sweep xs x).resume ys = x.resume ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [sweep_cons, ih (fun _ mem => grow (.tail _ mem)), resume_resume]
    exact fun _ mem => grow (by simp_all)

theorem sweep_append (p : Plan C) (h : p.single) (xs ys : List C) :
    sweep ys (p.solve xs) = p.solve (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simp [sweep]
  | cons a ys ih => rw [sweep_cons, p.resume_append h, ih, List.append_assoc]; rfl

end Answer

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
variable (s : Op → Signature (model d K) K) (mode : Policy)
  (e : Expr Op K (Fin d)) (c : Comp (model d K))

/-- For comparing strategies. The operational automatic solver can skip
generating the tail of this list. -/
def candidates := c :: (.top, []) :: (.bottom, []) :: propose s e c []

private theorem as_sweep :
    automatic s mode e c = Answer.sweep (candidates s e c) (resolve s mode e c []) := by
  unfold automatic candidates resolve
  rw [Answer.sweep_cons, Answer.resume_solve (List.nil_subset _),
    Answer.sweep_cons, Answer.sweep_cons]
  have skip (a : Answer (Comp (model d K))) (xs) :
      a.ifPending (fun _ => xs) = Answer.sweep xs a := by
    cases a <;> cases xs <;> rfl
  exact skip _ _

theorem automatic_single (h : (compile s mode e [] c).single) :
    automatic s mode e c = resolve s mode e c (candidates s e c) := by
  rw [as_sweep, resolve, Answer.sweep_append _ h]
  rfl

theorem automatic_resume {ys} (grow : candidates s e c ⊆ ys) :
    (automatic s mode e c).resume ys = resolve s mode e c ys := by
  rw [as_sweep, Answer.sweep_resume grow, resolve_resume _ _ _ _ (List.nil_subset _)]

end Yulang.Demand
