import Yulang.CommonRigidHeadInspection
import Yulang.I143SharedSandwich680

namespace Yulang.I143.C680.SharedSandwichAudit
open Common (Ty)
open SharedSandwich
open CommonEffectFormula (Formula)

def boolBelow : Observation := ⟨.belowIdentity,.base .bool,.base .bool,Common.rowEmpty,Common.rowEmpty⟩
def unitAbove : Observation := ⟨.aboveIdentity,.base .unit,.base .unit,Common.rowEmpty,Common.rowEmpty⟩

theorem boolean_alone : ∃ a, ∀ o ∈ [boolBelow], o.holds a := by
  refine ⟨.base .bool,?_⟩
  intro o found
  obtain rfl := List.mem_singleton.mp found
  exact Common.subtype_refl _

theorem unit_alone : ∃ a, ∀ o ∈ [unitAbove], o.holds a := by
  refine ⟨.base .unit,?_⟩
  intro o found
  obtain rfl := List.mem_singleton.mp found
  exact Common.subtype_refl _

private theorem bool_not_unit : ¬ Common.Subtype (.base .bool) (.base .unit) :=
  CommonRigidHeadInspection.rigid_mismatch rfl rfl (by decide) (by decide) (by decide)

theorem no_shared_instantiation : ¬ ∃ a, ∀ o ∈ [boolBelow,unitAbove], o.holds a := by
  intro share
  have necessary := (all_exact [boolBelow,unitAbove]).mp share
  exact bool_not_unit (necessary.2 boolBelow (by simp) unitAbove (by simp))

def boolTerm : TermObservation Empty := ⟨.belowIdentity,.base .bool,.base .bool,.empty,.empty⟩
def unitTerm : TermObservation Empty := ⟨.aboveIdentity,.base .unit,.base .unit,.empty,.empty⟩

theorem packet_rejects_conflict : ¬ (compiled (s := 1) [boolTerm,unitTerm]).Holds Empty.elim := by
  intro compiledOK
  have originalOK := (packet_exact [boolTerm,unitTerm] Empty.elim).mp compiledOK
  change ∃ ls : Fin 1 → Ty, _ at originalOK
  obtain ⟨ls,yes⟩ := originalOK
  change (boolTerm.eval Empty.elim).holds (ls 0) ∧
    (unitTerm.eval Empty.elim).holds (ls 0) ∧ True at yes
  exact no_shared_instantiation ⟨ls 0,fun o m => by
    rcases List.mem_cons.mp m with rfl | u
    · exact yes.1
    · obtain rfl := List.mem_singleton.mp u
      exact yes.2.1⟩

end Yulang.I143.C680.SharedSandwichAudit

#print axioms Yulang.I143.C680.SharedSandwich.feasible
#print axioms Yulang.I143.C680.SharedSandwich.Observation.exact
#print axioms Yulang.I143.C680.SharedSandwich.all_exact
#print axioms Yulang.I143.C680.SharedSandwich.choose
#print axioms Yulang.I143.C680.SharedSandwich.packet_exact
#print axioms Yulang.I143.C680.SharedSandwichAudit.boolean_alone
#print axioms Yulang.I143.C680.SharedSandwichAudit.unit_alone
#print axioms Yulang.I143.C680.SharedSandwichAudit.no_shared_instantiation
#print axioms Yulang.I143.C680.SharedSandwichAudit.packet_rejects_conflict
