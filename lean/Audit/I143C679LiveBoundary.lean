import Yulang.I143MultiRigidTrial679
import Yulang.CommonRigidHeadInspection

namespace Yulang.I143.C679.LiveBoundary
open Common (Ty Subtype)
open Core.PresenceGeneration (TyTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (localEnv)
open MultiRigidFactor (factor)

def live : Formula 1 (Empty ⊕ Fin 1) :=
  .or (.core (.tyLe (.var (.inr 0)) .bottom)) (.core (.tyLe .top (.var (.inr 0))))

theorem live_retained :
    (factor some live).tests = [] ∧ (factor some live).rest = live :=
  ⟨rfl,rfl⟩

private theorem bool_not_bottom : ¬ Subtype (.base .bool) .bottom :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)

private theorem top_not_bool : ¬ Subtype .top (.base .bool) :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)

/-- Extremal testing of each type comparison does not justify replacing
a live, state-dependent formula disjunction by the same two tests. -/
theorem live_switches_at_extrema :
    live.Holds (localEnv Empty.elim (fun _ => (.top : Ty))) ∧
    live.Holds (localEnv Empty.elim (fun _ => (.bottom : Ty))) ∧
    ¬ (Formula.forallTypes 1 live).Holds Empty.elim := by
  refine ⟨Or.inr (Common.subtype_refl _),Or.inl (Common.subtype_refl _),?_⟩
  intro all
  have middle : Subtype (.base .bool) .bottom ∨ Subtype .top (.base .bool) :=
    all (fun _ => .base .bool)
  exact middle.elim bool_not_bottom top_not_bool

end Yulang.I143.C679.LiveBoundary

#print axioms Yulang.I143.C679.LiveBoundary.live_retained
#print axioms Yulang.I143.C679.LiveBoundary.live_switches_at_extrema
