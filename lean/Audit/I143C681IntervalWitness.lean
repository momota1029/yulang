import Yulang.I143IntervalWitness681
import Yulang.CommonRigidHeadInspection

namespace Yulang.I143.C681.IntervalWitnessAudit
open Common (Ty Subtype)
open C680.SharedSandwich (Observation admissible)
open IntervalWitness (models lo hi)

def atBottom : Observation :=
  ⟨.aboveIdentity,.bottom,.bottom,Common.rowEmpty,Common.rowEmpty⟩
def atTop : Observation :=
  ⟨.belowIdentity,.top,.top,Common.rowEmpty,Common.rowEmpty⟩

private theorem top_not_bool : ¬ Subtype .top (.base .bool) :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)
private theorem bool_not_bottom : ¬ Subtype (.base .bool) .bottom :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)
private theorem top_not_bottom : ¬ Subtype .top .bottom :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)

theorem empty_interval_is_vacuous (q : Observation) :
    ∀ x, models [atTop,atBottom] x → q.holds x := by
  intro x hold
  have one := (atTop.exact x).mp (hold atTop (by simp))
  have two := (atBottom.exact x).mp (hold atBottom (by simp))
  exact False.elim (top_not_bottom (Common.subtype_trans one.1 two.2.1))

theorem endpoints_can_hide_disjunction :
    (atBottom.holds (lo []) ∨ atTop.holds (lo [])) ∧
    (atBottom.holds (hi []) ∨ atTop.holds (hi [])) ∧
    ∃ x, models [] x ∧ ¬ (atBottom.holds x ∨ atTop.holds x) := by
  refine ⟨Or.inl ?_,Or.inr ?_,.base .bool,?_,?_⟩
  · exact Common.subtype_refl _
  · exact Common.subtype_refl _
  · simp [models]
  · intro h
    rcases h with bottom | top
    · exact bool_not_bottom ((atBottom.exact _).mp bottom).2.1
    · exact top_not_bool ((atTop.exact _).mp top).1

theorem mixed_failures_need_an_interior_type :
    (∃ x, models [] x ∧ ¬ Subtype .top x ∧ ¬ Subtype x .bottom) ∧
    ¬ (¬ Subtype .top (lo []) ∧ ¬ Subtype (lo []) .bottom) ∧
    ¬ (¬ Subtype .top (hi []) ∧ ¬ Subtype (hi []) .bottom) := by
  refine ⟨⟨.base .bool,by simp [models],top_not_bool,bool_not_bottom⟩,
    fun h => h.2 (Common.subtype_refl _),fun h => h.1 (Common.subtype_refl _)⟩

end Yulang.I143.C681.IntervalWitnessAudit

#print axioms Yulang.I143.C681.IntervalWitness.meet_exact
#print axioms Yulang.I143.C681.IntervalWitness.exact
#print axioms Yulang.I143.C681.IntervalWitness.admissible_iff
#print axioms Yulang.I143.C681.IntervalWitness.endpoints
#print axioms Yulang.I143.C681.IntervalWitness.implies_iff
#print axioms Yulang.I143.C681.IntervalWitness.implies_one
#print axioms Yulang.I143.C681.IntervalWitness.failure_at_endpoint
#print axioms Yulang.I143.C681.IntervalWitness.excluded_lowers
#print axioms Yulang.I143.C681.IntervalWitness.excluded_uppers
#print axioms Yulang.I143.C681.IntervalWitnessAudit.empty_interval_is_vacuous
#print axioms Yulang.I143.C681.IntervalWitnessAudit.endpoints_can_hide_disjunction
#print axioms Yulang.I143.C681.IntervalWitnessAudit.mixed_failures_need_an_interior_type
