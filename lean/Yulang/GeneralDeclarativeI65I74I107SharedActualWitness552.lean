import Yulang.GeneralDeclarativeI65I74I107InvariantAmbientAudit552

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

abbrev OrdinaryTyAt552 (m : Assignment550) (expr : TyTerm Nat) : CommonNominalFullCarrier.Ty :=
  expr.eval CommonNominalFullCarrier.model m

def OccupiesOrdinarySpan552 (m : Assignment550) (lo hi value : TyTerm Nat) : Prop :=
  CommonNominalFullCarrier.Subtype (OrdinaryTyAt552 m lo) (OrdinaryTyAt552 m value) ∧
  CommonNominalFullCarrier.Subtype (OrdinaryTyAt552 m value) (OrdinaryTyAt552 m hi)

theorem one_shared_actual_value_implies_both_invariant_window_comparisons552
    {reg : Registry} {m : Assignment550} {key : Nat} {a b c d w : TyTerm Nat}
    (regAt : reg[key]? = some [invariantValueParameter552])
    (left : OccupiesOrdinarySpan552 m a b w) (right : OccupiesOrdinarySpan552 m c d w) :
    DeclaredSame reg m (oneInvariantWindow552 key (.ordinary a) (.ordinary b))
      (oneInvariantWindow552 key (.ordinary c) (.ordinary d)) := by
  have ab := CommonNominalFullCarrier.subtype_trans left.1 left.2
  have cd := CommonNominalFullCarrier.subtype_trans right.1 right.2
  have ad := CommonNominalFullCarrier.subtype_trans left.1 right.2
  have cb := CommonNominalFullCarrier.subtype_trans right.1 left.2
  exact ⟨.nominal regAt (.cons (.invariantValue (.ordinary ab) (.ordinary cd) (.ordinary ad) (.ordinary cb)) (.nil false)),
    .nominal regAt (.cons (.invariantValue (.ordinary cd) (.ordinary ab) (.ordinary cb) (.ordinary ad)) (.nil false))⟩

theorem the_two_interval_hops_can_have_separate_values_but_no_value_shared_by_every_window552
    (m : Assignment550) :
    ((∃ w, OccupiesOrdinarySpan552 m .bottom .bottom w ∧ OccupiesOrdinarySpan552 m .bottom .top w) ∧
     (∃ w, OccupiesOrdinarySpan552 m .bottom .top w ∧ OccupiesOrdinarySpan552 m .top .top w)) ∧
    ¬ (∃ w, OccupiesOrdinarySpan552 m .bottom .bottom w ∧
          OccupiesOrdinarySpan552 m .bottom .top w ∧ OccupiesOrdinarySpan552 m .top .top w) := by
  have bot := CommonNominalFullCarrier.subtype_refl .bottom
  have top := CommonNominalFullCarrier.subtype_refl .top
  have below := full_carrier_bottom_is_below_any_endpoint_value552 .top
  refine ⟨⟨⟨.bottom,⟨bot,bot⟩,⟨bot,below⟩⟩,⟨.top,⟨below,top⟩,⟨top,top⟩⟩⟩,?_⟩
  rintro ⟨w,low,_,high⟩
  exact full_carrier_top_is_not_below_bottom552 (CommonNominalFullCarrier.subtype_trans high.1 low.2)

end Yulang.I107FixedGoals550
