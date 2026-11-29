import Yulang.GeneralDeclarativeI65I74G06PacketSupport501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table)

theorem g06_availability_packet_can_be_recoded_if_the_same_site_and_local_data_are_read501
    (p : FullProblem) (t : Table)
    (frame₁ frame₂ : G06ReadFrame498 p) (conflict₁ conflict₂ : G06ReadConflict498)
    (key : G06SiteKey498) (ready : Bool) (w₁ w₂ : G06FiniteWitness498)
    (frame : frame₁ w₁.original = frame₂ w₂.original) (details : w₁.localData = w₂.localData) :
    checkG06ConcreteEnvelope499 p t frame₁ conflict₁ (.inr (g06AvailabilityReport500 ready key)) (.inr w₁) =
    checkG06ConcreteEnvelope499 p t frame₂ conflict₂ (.inr (g06AvailabilityReport500 ready key)) (.inr w₂) := by
  cases ready <;>
    simp only [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,g06AvailabilityReport500,
      checkG06LocalWire498, Bool.false_eq_true,ite_false,ite_true]
  all_goals
    split
    · rfl
    · split
      · simp [checkG06NamedAvailability498,frame,details]
      · rfl

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
