import Yulang.I143UpperBridge679
import Yulang.CommonEffectClauseNormalisation

namespace Yulang.I143.C679.UpperBridgeAudit
open StructuredUpper (Capture)
open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectFormula (Formula)

private def c : Capture Empty :=
  ⟨.empty,.empty,.empty,.empty,.empty,.empty,
    .base .unit,.base .unit,.arrow .bottom .empty .top .empty,.bottom⟩

private def pureBound : TyTerm (Empty ⊕ Fin 1) :=
  c.sides.2.subst (fun n => match n with
    | .inl v => v.elim
    | .inr _ => .pure .bottom)

private def source : TyTerm ((Empty ⊕ Fin 1) ⊕ Fin 1) :=
  c.sides.1.rename (Sum.map Sum.inl id)

private def upper : Formula 1 Empty :=
  .existsTypes 1 (.and (.core (.tyLe (.var (.inr 0)) pureBound))
    (.forallTypes 1 (.core (.tyLe source (.var (.inl (.inr 0)))))))

private def changed : Formula 1 Empty :=
  let target := TyTerm.arrow (.arrow (.arrow .bottom .empty .top .empty) .empty .bottom .empty)
    .empty (.var (.inr 0)) .empty
  .forallTypes 1 (.core (.tyLe c.sides.1 target))

private def direct : Formula 1 Empty := c.original

#guard (UpperBridge.tryOne direct).isSome
#guard (UpperBridge.tryOne changed).isNone
#guard (CommonEffectClauseNormalisation.normalise upper).isNone
#guard (CommonEffectClauseNormalisation.normalise (UpperBridge.linked upper)).isSome

theorem original_requires_quantifier :
    (CommonEffectClauseNormalisation.normalise upper).isNone = true := by cbv

theorem linked_is_normalisable :
    (CommonEffectClauseNormalisation.normalise (UpperBridge.linked upper)).isSome = true := by cbv

theorem capture_edit_rejected : (UpperBridge.tryOne changed).isNone = true := by cbv

theorem linked_preserves_upper_witness :
    (UpperBridge.linked upper).Holds Empty.elim ↔ upper.Holds Empty.elim :=
  UpperBridge.linked_exact _ _

end Yulang.I143.C679.UpperBridgeAudit

#print axioms Yulang.I143.C679.ScopedUpper.upper_exact
#print axioms Yulang.I143.C679.ScopedUpper.pass_exact
#print axioms Yulang.I143.C679.StructuredUpper.structured
#print axioms Yulang.I143.C679.StructuredUpper.Capture.lower_exact
#print axioms Yulang.I143.C679.UpperBridge.extract_exact
#print axioms Yulang.I143.C679.UpperBridge.tryOne_exact
#print axioms Yulang.I143.C679.UpperBridge.linked_exact
#print axioms Yulang.I143.C679.UpperBridgeAudit.capture_edit_rejected
#print axioms Yulang.I143.C679.UpperBridgeAudit.original_requires_quantifier
#print axioms Yulang.I143.C679.UpperBridgeAudit.linked_is_normalisable
#print axioms Yulang.I143.C679.UpperBridgeAudit.linked_preserves_upper_witness
