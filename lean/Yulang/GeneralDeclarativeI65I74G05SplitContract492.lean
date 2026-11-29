import Yulang.GeneralDeclarativeI65I74G05Close492

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open GeneralDeclarations (Declaration)

/-- A proof intermediate for separating the two directions of the
protocol; this is not a replacement for the independent source rule. -/
def g05DecodedVerdict492 (test : G05LocalChecker487) : G05LocalMeaning487 :=
  fun i ord d v => ∃ token, test i ord d token = some v

theorem g05_decoder_range_has_both_formal_protocol_directions492
    (test : G05LocalChecker487) : G05ExactLocalProtocol487 test (g05DecodedVerdict492 test) :=
  ⟨fun _ _ _ tok _ read => ⟨tok,read⟩,fun _ _ _ _ existsTok => existsTok⟩

theorem g05_report_local_meaning_can_transport_only_at_its_actual_nonrecursive_rows492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {Allowed : Nat → CandidateVisitKey485 n → Prop} {a b : G05LocalMeaning487} {r : G05Report487 n}
    (valid : G05ExactCandidateReport487 p gd pos rel coords Allowed a r)
    (lift : ∀ (i : Fin (visible485 p).length) (row : G05CandidateRow487 n) (d : Declaration) v,
      r.rows[i.val]? = some row → OriginalRosterCell485 p i.val (row.ordinal,d) →
      row.mark = .nonrecursive v → a i.val row.ordinal d v → b i.val row.ordinal d v) :
    G05ExactCandidateReport487 p gd pos rel coords Allowed b r := by
  refine ⟨valid.1,valid.2.1,?_⟩
  intro i
  obtain ⟨row,d,stored,loc,visits,correct⟩ := valid.2.2 i
  refine ⟨row,d,stored,loc,visits,?_⟩
  cases branch : row.mark with
  | requiredCycle => rwa [branch] at correct
  | nonrecursive v =>
    rw [branch] at correct
    exact ⟨correct.1,lift i row d v stored loc branch correct.2⟩

/-- The soundness half never needs a producer for the independent local rule. -/
theorem g05_accepted_wire_is_sound_from_only_the_local_decoder_soundness_direction492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {r : G05Report487 n} {w : G05FiniteWitness487 n}
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (meaning : G05LocalMeaning487)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v)
    (evidence : G05LocalEvidence487)
    (modelSound : ∀ m : Model, FitsFull p.state m → ∀ i ord d v, meaning i ord d v → evidence m i ord d v)
    (accept : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr w) = true) :
    w.roots.map Checkpoint.which = coords ∧ G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r ∧
      G05HasOriginalModelEvidence487 p gd pos rel coords Allowed evidence r := by
  obtain ⟨roots,decoded,_⟩ :=
    verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
      Allowed scope (g05DecodedVerdict492 test) (g05_decoder_range_has_both_formal_protocol_directions492 test)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) accept
  have exactReport := g05_report_local_meaning_can_transport_only_at_its_actual_nonrecursive_rows492
    (b := meaning) decoded (fun i row d v _ _ _ h => by
      obtain ⟨token,checked⟩ := h
      exact localSound i.val row.ordinal d token v checked)
  exact ⟨roots,exactReport,
    exact_original_g05_candidate_report_carries_evidence_for_every_fitting_model487 exactReport modelSound⟩

/-- To reify this report the producer need only cover this report's
actual nonrecursive entries. Global decoder soundness is not used in
this existence direction. -/
theorem g05_exact_report_reifies_from_local_token_availability_at_its_reported_slots_only492
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (meaning : G05LocalMeaning487) (r : G05Report487 n)
    (exactReport : G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r)
    (available : ∀ (i : Fin (visible485 p).length) (row : G05CandidateRow487 n) (d : Declaration) v,
      r.rows[i.val]? = some row → OriginalRosterCell485 p i.val (row.ordinal,d) →
      row.mark = .nonrecursive v → meaning i.val row.ordinal d v →
      ∃ token, test i.val row.ordinal d token = some v) :
    ∃ w : G05FiniteWitness487 n, w.roots.map Checkpoint.which = coords ∧
      checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr w) = true := by
  have decoded := g05_report_local_meaning_can_transport_only_at_its_actual_nonrecursive_rows492
    (b := g05DecodedVerdict492 test) exactReport available
  exact independently_exact_g05_reports_reify_without_an_observation_order_or_arity_assumption488
    p gd pos rel coords permit test Allowed (g05DecodedVerdict492 test) scope
    (g05_decoder_range_has_both_formal_protocol_directions492 test) r decoded

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
