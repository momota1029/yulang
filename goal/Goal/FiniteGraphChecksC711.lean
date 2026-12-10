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
  FiniteGraphPacket.positive_model _ (by decide +kernel)

theorem atom_ceiling_has_no_instance : ¬ ∃ t, badAtom.Instance t :=
  FiniteGraphPacket.negative_impossibility _ (by decide +kernel)

theorem demand_has_no_instance : ¬ ∃ t, badDemand.Instance t :=
  FiniteGraphPacket.negative_impossibility _ (by decide +kernel)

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

namespace Yulang.Goal.ClosedRecordCycles

private abbrev leftNode (a : Ty (Fin 3) .producer) : Ty (Fin 3) .producer :=
  .record (.cons 0 (.record (.cons 1 a .nil)) (.cons 2 .int .nil))
private def cycle (leaf : Ty (Fin 3) .producer) : Scheme :=
  ⟨3,[.subtype (.param 0) (.record (.cons 0 (.param 1) .nil)),
      .subtype (.param 1) (.record (.cons 1 (.param 0) .nil)),
      .subtype (.param 0) (.record (.cons 2 (.param 2) .nil)),
      .accepts (leftNode leaf) (.param 0),
      .subtype (.record (.cons 1 .never .nil)) (.param 1),
      .subtype .int (.param 2)],.param 0⟩

/-- An actual two-node cycle with a branch to a sink. Both sorts of
incoming bound are present, and the first source need not be bottom. -/
theorem branching_cycle_has_model : ∃ t, (cycle .never).Instance t :=
  (FiniteRecordNetwork.check_exact _ _ (by cbv)).mp rfl

/-- The identical written cycle fails with a nonbottom observed leaf.
This is a finite obstruction, not a rejection of recursive constraints. -/
theorem branching_cycle_finite_obstruction : ¬ ∃ t, (cycle .int).Instance t :=
  fun witness => Bool.false_ne_true ((FiniteRecordNetwork.check_exact _ _ (by cbv)).mpr witness)

theorem branching_cycle_normalized_decision :
    GraphNormalize.decision (cycle .never) = some true ∧
    GraphNormalize.decision (cycle .int) = some false :=
  ⟨by cbv,by cbv⟩

private def sameLabelFork (includeRight : Bool) : Scheme :=
  let source : Ty (Fin 4) .producer :=
    .record (.cons 0 (.record (.cons 1 .never
      (if includeRight then .cons 2 .never .nil else .nil))) .nil)
  ⟨4,[.subtype (.param 0) (.record (.cons 0 (.param 1) .nil)),
      .subtype (.param 0) (.record (.cons 0 (.param 2) .nil)),
      .subtype (.param 1) (.record (.cons 1 (.param 3) .nil)),
      .subtype (.param 2) (.record (.cons 2 (.param 3) .nil)),
      .accepts (.param 3) (.param 0),
      .accepts source (.param 0)],.param 0⟩

/-- Both targets of the same field impose requirements on its one
visible payload. The cycle after that fork is genuinely written. -/
theorem coincident_labels_do_not_split_payload :
    GraphNormalize.decision (sameLabelFork true) = some true ∧
    ¬ ∃ t, (sameLabelFork false).Instance t := by
  refine ⟨by cbv,?_⟩
  exact GraphNormalize.no_has_no_model _ (by cbv)

#guard GraphNormalize.decision (sameLabelFork false) == some false

#print axioms branching_cycle_has_model
#print axioms branching_cycle_finite_obstruction
#print axioms branching_cycle_normalized_decision
#print axioms coincident_labels_do_not_split_payload

end Yulang.Goal.ClosedRecordCycles
