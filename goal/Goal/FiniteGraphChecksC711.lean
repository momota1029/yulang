import Goal.FiniteGraphPacket
import Goal.SharedSourceChecksC711
import Goal.TaggedCaseChecksC709
import Goal.DemandContainmentChecksC711
import Goal.BottomCertificateC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteGraphChecksC711

abbrev routeInput : List (Bound (Fin 4)) :=
  [.subtype .int (.param 0),.subtype .bool (.param 1),
   .subtype (.param 0) (.param 2),.subtype (.param 1) (.param 2),
   .subtype (.param 2) (.param 3),.subtype (.param 3) (.param 2)]

abbrev allowedJoin : Scheme :=
  ⟨4,.subtype (.param 3) (.union .int .bool)::routeInput,.param 3⟩
abbrev badAtom : Scheme :=
  ⟨4,.subtype (.param 3) .int::routeInput,.param 3⟩
abbrev badDemand : Scheme :=
  ⟨4,.accepts (.param 3) .bool::routeInput,.param 3⟩
abbrev unparsed : Scheme :=
  ⟨1,[.subtype (.param 0) (.record (.cons 0 (.param 0) .nil))],.param 0⟩

#guard FiniteGraphPacket.check allowedJoin == some true
#guard FiniteGraphPacket.check badAtom == some false
#guard FiniteGraphPacket.check badDemand == some false
#guard FiniteGraphPacket.check unparsed == none

theorem chooses_join_through_cycle : ∃ t, allowedJoin.Instance t :=
  FiniteGraphPacket.positive_model _ rfl

theorem atom_ceiling_has_no_instance : ¬ ∃ t, badAtom.Instance t :=
  FiniteGraphPacket.negative_impossibility _ rfl

theorem demand_has_no_instance : ¬ ∃ t, badDemand.Instance t :=
  FiniteGraphPacket.negative_impossibility _ rfl

theorem unknown_is_not_untypable : unparsed.Instance .never :=
  BottomCertificateC711.cycle_has_finite_instance

open SharedSourceChecksC711 TaggedCaseChecksC709 in
#guard (raw env localMatch).any (fun s => FiniteGraphPacket.check s == some true)

open SharedSourceChecksC711 in
#guard (raw signed nestedCall).any (fun s => FiniteGraphPacket.check s == none)

#print axioms chooses_join_through_cycle
#print axioms atom_ceiling_has_no_instance
#print axioms demand_has_no_instance

end Yulang.Goal.FiniteGraphChecksC711
