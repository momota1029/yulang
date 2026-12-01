import Yulang.GeneralDeclarativeI65I74G21OriginalArrowProvenance549
import Yulang.GeneralDeclarativeI65I74G21PositiveFixedPayloadMismatch549

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model)
open GeneralDeclarativeWitnessDeclaredState357 (evaluate)

def readOlderArrowHeads (lookup : Nat → Option GroundPayloadCode) :
    TyTerm Nat → Option (GroundPayloadCode × GroundPayloadCode)
  | .arrow a _ b _ => do
    let i ← readFrameGroundPayload lookup a
    let o ← readFrameGroundPayload lookup b
    pure (i,o)
  | _ => none

theorem older_arrow_head_codes_require_no_finiteness_assumption_on_the_original_effects
    (lookup : Nat → Option GroundPayloadCode) {old : AuthoredAssignment541}
    (cert : groundedValueFrame lookup old) {t : TyTerm Nat} {i o : GroundPayloadCode}
    (read : readOlderArrowHeads lookup t = some (i,o)) :
    ∃ r u : Common.Row, t.eval CommonNominalFullCarrier.model old =
      CommonNominalFullCarrier.arrow i.meaning r o.meaning u := by
  cases t with
  | arrow a r b u =>
    unfold readOlderArrowHeads at read
    obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨y,last,done⟩ := Option.bind_eq_some_iff.mp rest
    have eqs := Prod.mk.inj (Option.some.inj done)
    refine ⟨r.eval CommonNominalFullCarrier.model old,u.eval CommonNominalFullCarrier.model old,?_⟩
    change CommonNominalFullCarrier.arrow _ _ _ _ = _
    rw [certified_codes_for_written_variables_survive_original_row_replacement lookup cert
      (fun _ => rfl) a x first,
      certified_codes_for_written_variables_survive_original_row_replacement lookup cert
      (fun _ => rfl) b y last,eqs.1,eqs.2]
  | _ => cases read

theorem actual_visible_pair_fit_forces_endpoint_agreement_even_with_arbitrary_fixed_effect_predicates
    (s : State) (seed m : Model) (k : CapturedArrow)
    (i o : GroundPayloadCode) (r u : Common.Row)
    (oldValue : (seed.assignment k.valueName).1 = CommonNominalFullCarrier.arrow i.meaning r o.meaning u)
    (left : k.before ∈ s.current.visible) (right : k.after ∈ s.current.visible)
    (freedom : independentCapture k) (fit : ScopedFit s seed m) :
    i.meaning = k.domain.eval CommonNominalFullCarrier.model seed.assignment ∧
      o.meaning = k.codomain.eval CommonNominalFullCarrier.model seed.assignment := by
  have beforeAfter := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _
    m.authoredValues fit.1.1.2 k.before left k.after right rfl
  have kept := (fit.2 k.valueName).symm.trans oldValue
  simp only [authoredCanonicalValue540,CapturedArrow.before,CapturedArrow.after,List.map_cons,List.map_nil,evaluate,
    GeneralDeclarativeWitnessDeclaredState357.Value.mk.injEq,true_and,List.cons.injEq,Sum.inl.injEq,TyTerm.eval]
    at beforeAfter
  rw [kept] at beforeAfter
  have compare := CommonNominalSyntax.Layer.arrow.inj beforeAfter.1
  exact ⟨(CommonNominalSyntax.State.node.inj compare.1).trans
      (a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
        seed.assignment m.assignment fit.2 k.domain freedom.1).symm,
    (CommonNominalSyntax.State.node.inj compare.2.2.1).trans
      (a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
        seed.assignment m.assignment fit.2 k.codomain freedom.2).symm⟩

end Yulang.G21OriginalKind535.FixedEffect545
