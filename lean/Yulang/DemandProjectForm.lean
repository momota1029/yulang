import Yulang.DemandForm
import Yulang.DemandPortSolve
import Yulang.DemandPortProbe

/-!
# Sharing an exact body summary across all demands

The body guard is imposed once, outside the consumer circuit. This
also checks the body on paths which ignore the result. For a fixed
argument assignment, the exact output satisfies every demand that
any widening of that output could satisfy.
-/

namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

namespace Form

variable {d n : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M

private theorem lower_result {v : Fin n → C} {a b : C} (le : Comp.le M a b)
    (q : Circuit (Spine.Goal n C)) :
    q.Holds (Spine.Fits v b) → q.Holds (Spine.Fits v a) := by
  apply Circuit.Holds_mono
  rintro (⟨i, c⟩ | c) h
  · exact h
  · exact ⟨.trans le.1 h.1, fun o ho => h.2 o (le.2 o ho)⟩

variable [DecidableEq K]

def project (p : Form (Fin n) d K) (q : Circuit C) : Circuit (Test (Fin n) d K) :=
  Circuit.conj p.guard ((q.subst (Spine.describe n (Nat.le_refl n))).subst fun
    | .inl (i, c) => .atom (.lo i c)
    | .inr c => p.port.test c)

theorem project_spec (p : Form (Fin n) d K) (q : Circuit C) (v : Fin n → C) :
    (p.project q).Holds (Test.Holds v) ↔ p.guard.Holds (Test.Holds v) ∧
      (q.subst (Spine.describe n (Nat.le_refl n))).Holds (Spine.Fits v (p.port.read v)) := by
  rw [project, Circuit.conj_iff]
  refine and_congr Iff.rfl (Circuit.subst_iff _ _ _ _ ?_)
  rintro (⟨i, c⟩ | c)
  · exact Iff.rfl
  · exact Port.test_iff v p.port c

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {body : Expr Op K (Fin d)}
  {uses : Plan (Comp (model d K))} {budget rest : Nat}
  {p : Form (Fin n) d K} {q : Circuit (Comp (model d K))}
  {cap : Option Nat} {b : Bool}

theorem project_iff (h : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q, rest))
    (exactBody : ∀ v : Fin n → C, Exact s (((List.ofFn v).map Binding.mono) ++ Γ) v body p) :
    (∃ v, (p.project q).Holds (Test.Holds v)) ↔ Shared s Γ (Spine.lams n body) uses := by
  rw [Spine.shared_iff]
  refine exists_congr fun v => ?_
  rw [project_spec]
  constructor
  · rintro ⟨guard, accepts⟩
    exact ⟨p.port.read v, (exactBody v _).mpr ⟨guard, .refl _, row_refl _⟩,
      (Spine.goals_iff h r v _).mp accepts⟩
  · rintro ⟨c, typed, used⟩
    obtain ⟨guard, le⟩ := (exactBody v c).mp typed
    exact ⟨guard, lower_result le _ ((Spine.goals_iff h r v c).mpr used)⟩

def answer (p : Form (Fin n) d K) (cap : Option Nat) (q : Circuit C) : Option Bool :=
  let constraints := p.project q
  match probe constraints with
  | some b => some b
  | none => solve cap constraints

theorem answer_spec (hit : p.answer cap q = some b) :
    b = true ↔ ∃ v, (p.project q).Holds (Test.Holds v) := by
  simp only [answer] at hit
  split at hit
  · rename_i value result
    cases hit
    exact probe_iff result
  · exact solve_iff hit

theorem answer_iff (h : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q, rest))
    (exactBody : ∀ v : Fin n → C, Exact s (((List.ofFn v).map Binding.mono) ++ Γ) v body p)
    (hit : p.answer cap q = some b) :
    b = true ↔ Shared s Γ (Spine.lams n body) uses :=
  (answer_spec hit).trans (project_iff h r exactBody)

theorem answer_unlimited (p : Form (Fin n) d K) (q : Circuit C) :
    ∃ b, p.answer none q = some b := by
  simp only [answer]
  split
  · exact ⟨_, rfl⟩
  · exact solve_unlimited _

theorem answer_none_iff (h : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q, rest))
    (exactBody : ∀ v : Fin n → C, Exact s (((List.ofFn v).map Binding.mono) ++ Γ) v body p) :
    p.answer none q = some true ↔ Shared s Γ (Spine.lams n body) uses := by
  obtain ⟨b, hit⟩ := answer_unlimited p q
  rw [hit, Option.some.injEq, answer_iff h r exactBody hit]

end Form
end Yulang.Demand.Interface
