import Yulang.GeneralDeclarativeI65I74G21OlderArrowHeadsWithoutRows549

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullCarrier (Ty)
open GeneralDeclarativeI65 (State Model)
open GeneralDeclarativeWitnessDeclaredState357 (evaluate)

inductive KnownEndpointSide where
  | input
  | output

def KnownEndpointSide.pick {T : Type} (s : KnownEndpointSide) (a b : T) : T :=
  match s with
  | .input => a
  | .output => b

def KnownEndpointSide.written (s : KnownEndpointSide) (k : CapturedArrow) : TyTerm Nat :=
  s.pick k.domain k.codomain

def readOneOlderArrowEndpoint (s : KnownEndpointSide) (lookup : Nat → Option GroundPayloadCode) :
    TyTerm Nat → Option GroundPayloadCode
  | .arrow a _ b _ => readFrameGroundPayload lookup (s.pick a b)
  | _ => none

theorem a_single_readable_older_endpoint_ignores_the_finite_representability_of_the_other_endpoint
    (side : KnownEndpointSide) (lookup : Nat → Option GroundPayloadCode) {old : AuthoredAssignment541}
    (cert : groundedValueFrame lookup old) {t : TyTerm Nat} {c : GroundPayloadCode}
    (read : readOneOlderArrowEndpoint side lookup t = some c) :
    ∃ (i o : Ty) (r u : Common.Row),
      t.eval CommonNominalFullCarrier.model old = CommonNominalFullCarrier.arrow i r o u ∧
      c.meaning = side.pick i o := by
  cases t with
  | arrow a r b u =>
    refine ⟨a.eval CommonNominalFullCarrier.model old,b.eval CommonNominalFullCarrier.model old,
      r.eval CommonNominalFullCarrier.model old,u.eval CommonNominalFullCarrier.model old,rfl,?_⟩
    have eq := (certified_codes_for_written_variables_survive_original_row_replacement
      lookup cert (fun _ => rfl) (side.pick a b) c read).symm
    cases side <;> exact eq
  | _ => cases read

theorem every_original_fit_requires_each_readable_fixed_endpoint_to_match_separately
    (s : State) (seed m : Model) (k : CapturedArrow)
    (side : KnownEndpointSide) (i o : Ty) (r u : Common.Row)
    (val : (seed.assignment k.valueName).1 = CommonNominalFullCarrier.arrow i r o u)
    (left : k.before ∈ s.current.visible) (right : k.after ∈ s.current.visible)
    (free : valueHasNoWrittenRowVariables543 (side.written k) = true) (fit : ScopedFit s seed m) :
    side.pick i o = (side.written k).eval CommonNominalFullCarrier.model seed.assignment := by
  have beforeAfter := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _
    m.authoredValues fit.1.1.2 k.before left k.after right rfl
  have kept := (fit.2 k.valueName).symm.trans val
  simp only [authoredCanonicalValue540,CapturedArrow.before,CapturedArrow.after,List.map_cons,List.map_nil,evaluate,
    GeneralDeclarativeWitnessDeclaredState357.Value.mk.injEq,true_and,List.cons.injEq,Sum.inl.injEq,TyTerm.eval]
    at beforeAfter
  rw [kept] at beforeAfter
  have compare := CommonNominalSyntax.Layer.arrow.inj beforeAfter.1
  have eq := a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
    seed.assignment m.assignment fit.2 (side.written k) free
  cases side
  · exact (CommonNominalSyntax.State.node.inj compare.1).trans eq.symm
  · exact (CommonNominalSyntax.State.node.inj compare.2.2.1).trans eq.symm

end Yulang.G21OriginalKind535.FixedEffect545
