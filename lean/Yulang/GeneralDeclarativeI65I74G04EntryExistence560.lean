import Yulang.GeneralDeclarativeI65I74G04Entry485
import Yulang.GeneralDeclarativeI65I74G04ProducerExistence480

namespace Yulang.GeneralDeclarativeI65.I72.Producer479
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions graphOf)
open LiteralVisits473 (GuardedObservationInput)
open TypedRootSafety482 (AllRootSafe)
open InputCoordinates475 (SamePhaseInputObservation478 SafeEdgeTrail477)
open QuotientObservation471 (ReturnsUpToEquality)
open CommonRoleRegularGraph (successors)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeTermWalk322 (Walk)
open GeneralDeclarativeRepeatedActual323 (eqAt)

/-- The root indices cover every actual request argument in its original order.
The independent observation guard is required at each listed site. -/
def SignedRootGuard560 (p : FullProblem) {n : Nat} (pos : Positions n)
    (rel : List (Fin n × Fin n)) (roots : List (Fin n)) : Prop :=
  AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (fun a => a.lower)) roots ∧
    ∀ site ∈ roots, GuardedObservationInput p.old.state.core pos rel site

def SignedEntryMeaning560 (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n × List (Fin n)) : Prop :=
  ∃ event : TypedInput p gd pos rel, basis.ExactFor event ∧ IssueIsFaithful basis event wire.1 ∧
    SignedRootGuard560 p pos rel wire.2 ∧ report = event.report

/-- A Boolean witness for the proposition G04Entry. The signed clause uses
classical decidability; it is not an executable signed source verifier. -/
noncomputable def entryExistenceWitness560 (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (n : Nat) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (basis : PriorPhase) :
    Sum Flat481.FlatReport SamePhaseInputObservation478 →
    Sum Flat481.FlatWitness (InputInspectionWire n × List (Fin n)) → Bool
  | .inl report, .inl wire => Flat481.check_full_flat p report wire
  | .inl _, .inr _ => false
  | .inr _, .inl _ => false
  | .inr report, .inr wire =>
      @decide (SignedEntryMeaning560 p gd pos rel basis report wire)
        (Classical.propDecidable _)

theorem signed_entry_existence_witness_exact560 (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (n : Nat) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n × List (Fin n)) :
    entryExistenceWitness560 p gd n pos rel basis (.inr report) (.inr wire) = true ↔
      SignedEntryMeaning560 p gd pos rel basis report wire := by
  simp [entryExistenceWitness560]

theorem exact_signed_wire_retains_its_terminal_trail_and_all_original_models560
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    {basis : PriorPhase} {wire : InputInspectionWire n}
    (event : TypedInput p gd pos rel) (faithful : IssueIsFaithful basis event wire) :
    (event.report.outcome.2.2.2 = true ↔
      ReturnsUpToEquality (graphOf p.old.state.core pos) event.final.index) ∧
    SafeEdgeTrail477 (successors (graphOf p.old.state.core pos))
      (ReturnsUpToEquality (graphOf p.old.state.core pos)) event.root.index
      (wire.route.trail.tail.map (fun x => x.2.which)) event.final.index ∧
    ∃ rebuilt : Expr,
      (∀ m : Model, FitsFull p.state m →
        eqAt m.assignment (.variable event.head.orig.capture.lower) rebuilt) ∧
      Walk .actual rebuilt event.head.orig.code event.uses := by
  obtain ⟨trail, terminal⟩ := declarative_trail_reads_existing_edges_and_returns_at_the_terminal479
    event.visits
  refine ⟨terminal, ?_, independent_input_has_one_walk_in_every_original_full_fit479 event⟩
  rw [faithful.1.2.2.2.2]
  exact .step event.enters.edge event.rootSafe trail

theorem an_exact_input_issues_a_finite_accepted_wire_with_the_same_roots560
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {basis : PriorPhase}
    (event : TypedInput p gd pos rel) (prior : basis.ExactFor event)
    (roots : List (Fin n)) (rootsOk : SignedRootGuard560 p pos rel roots) :
    ∃ wire : InputInspectionWire n, IssueIsFaithful basis event wire ∧
      entryExistenceWitness560 p gd n pos rel basis (.inr event.report) (.inr (wire, roots)) =
        true := by
  obtain ⟨wire, faithful⟩ := every_qualified_event_has_a_faithful_finite_wire480
    n p gd pos rel basis event prior
  exact ⟨wire, faithful, (signed_entry_existence_witness_exact560 ..).mpr
    ⟨event, prior, faithful, rootsOk, rfl⟩⟩

/-- The five clauses of the unchanged propositional contract. Only its
existential witness for signed acceptance is noncomputable. -/
theorem fixed_g04_entry_holds_propositionally560 : G04Entry := by
  intro p gd
  refine ⟨entryExistenceWitness560 p gd, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rfl
  · intros
    exact ⟨rfl, rfl⟩
  · intro n pos rel basis report wire
    exact signed_entry_existence_witness_exact560 p gd n pos rel basis report wire
  · intro n pos rel basis event exactPrior rootsExist
    obtain ⟨roots, rootsOk⟩ := rootsExist
    obtain ⟨wire, faithful, accepted⟩ :=
      an_exact_input_issues_a_finite_accepted_wire_with_the_same_roots560
        event exactPrior roots rootsOk
    exact ⟨(wire, roots), faithful, rootsOk, accepted⟩
  · intro n pos rel basis report wire ran
    obtain ⟨event, prior, faithful, rootsOk, same⟩ :=
      (signed_entry_existence_witness_exact560 p gd n pos rel basis report wire).mp ran
    obtain ⟨bit, trail, models⟩ :=
      exact_signed_wire_retains_its_terminal_trail_and_all_original_models560 event faithful
    refine ⟨event, prior, faithful, same, rootsOk, ?_, trail, models⟩
    rw [same]
    exact bit

end Yulang.GeneralDeclarativeI65.I72.Producer479
