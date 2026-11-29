import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502
import Yulang.GeneralDeclarativeI65I74G04ProducerExistence480

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open Producer479 (PriorPhase TypedInput InputPhaseEmission IssueIsFaithful
  every_qualified_event_has_a_faithful_finite_wire480
  g04_producer_proved_scoped480 named_producer_retains_the_independent_same_state_meaning479)
open InputCoordinates475 (SafeEdgeTrail477)
open ObservationAlternatives473 (graphOf)
open QuotientObservation471 (ReturnsUpToEquality)
open CommonRoleRegularGraph (successors)

private noncomputable def scopedSignedIssuer502 : InputPhaseEmission := by
  classical
  exact fun n p gd pos rel basis event =>
    if valid : InitialSourceGrant502 basis event then
      some (Classical.choose (every_qualified_event_has_a_faithful_finite_wire480
        n p gd pos rel basis event valid))
    else none

theorem the_existing_scoped_G04_replay_fills_the_signed_supply_both_ways502 :
    ∃ emit : InputPhaseEmission,
    ∀ (n : Nat) (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
      (pos : Positions n) (rel : List (Fin n × Fin n))
      (basis : PriorPhase) (event : TypedInput p gd pos rel),
      (∀ wire, emit n p gd pos rel basis event = some wire →
        InitialSourceGrant502 basis event ∧ IssueIsFaithful basis event wire) ∧
      (InitialSourceGrant502 basis event →
        ∃ wire, emit n p gd pos rel basis event = some wire ∧ IssueIsFaithful basis event wire) := by
  classical
  refine ⟨scopedSignedIssuer502,?_⟩
  intro n p gd pos rel basis event
  constructor
  · intro wire got
    by_cases grant : InitialSourceGrant502 basis event
    · have encoded := every_qualified_event_has_a_faithful_finite_wire480 n p gd pos rel basis event grant
      have eq : Classical.choose encoded = wire := by
        simpa [scopedSignedIssuer502,grant,encoded] using got
      exact ⟨grant,eq ▸ Classical.choose_spec encoded⟩
    · simp [scopedSignedIssuer502,grant] at got
  · intro grant
    have encoded := every_qualified_event_has_a_faithful_finite_wire480 n p gd pos rel basis event grant
    exact ⟨Classical.choose encoded,by simp [scopedSignedIssuer502,grant],Classical.choose_spec encoded⟩

theorem a_granted_G04_event_replays_without_inventing_a_new_prior_and_keeps_full_fit_meaning502
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    (basis : PriorPhase) (event : TypedInput p gd pos rel)
    (grant : InitialSourceGrant502 basis event) :
    ∃ w, IssueIsFaithful basis event w ∧
      (event.report.outcome.2.2.2 = true ↔
        ReturnsUpToEquality (graphOf p.old.state.core pos) event.final.index) ∧
      SafeEdgeTrail477 (successors (graphOf p.old.state.core pos))
        (ReturnsUpToEquality (graphOf p.old.state.core pos)) event.root.index
        (w.route.trail.tail.map (fun x => x.2.which)) event.final.index ∧
      ∃ rebuilt : GeneralNominalCenteredHeadMatExpressions.Expr,
        (∀ m : I72.Model, FitsFull p.state m →
          GeneralDeclarativeRepeatedActual323.eqAt m.assignment (.variable event.head.orig.capture.lower) rebuilt) ∧
        GeneralDeclarativeTermWalk322.Walk .actual rebuilt event.head.orig.code event.uses := by
  obtain ⟨_,wire,_,faithful,sign,safe,model⟩ :=
    named_producer_retains_the_independent_same_state_meaning479 g04_producer_proved_scoped480 basis event grant
  exact ⟨wire,faithful,sign,safe,model⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
