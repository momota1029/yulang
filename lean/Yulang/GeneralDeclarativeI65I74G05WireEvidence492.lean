import Yulang.GeneralDeclarativeI65I74G05SplitContract492
import Yulang.GeneralDeclarativeI65I74G05FiniteRosterIntegrity488

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open GeneralDeclarations (Declaration)

def G05ActualWireLocalModelEvidence492 {n : Nat} (p : FullProblem) (test : G05LocalChecker487)
    (r : G05Report487 n) (w : G05FiniteWitness487 n) (evidence : G05LocalEvidence487) : Prop :=
  ∀ (model : Model), FitsFull p.state model →
    ∀ (i : Fin (visible485 p).length) (row : G05CandidateRow487 n) (d : Declaration) token v,
      r.rows[i.val]? = some row → OriginalRosterCell485 p i.val (row.ordinal,d) →
      row.mark = .nonrecursive v → w.localTokens[i.val]? = some (some token) →
      test i.val row.ordinal d token = some v → evidence model i.val row.ordinal d v

/-- Exact accepted structural rows need a model interpretation of their
own decoded local receipts only, not of hypothetical other tokens. -/
theorem g05_exact_accepted_wire_needs_model_evidence_only_at_its_present_local_tokens492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {r : G05Report487 n} {w : G05FiniteWitness487 n}
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (exactReport : G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r)
    (checked : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr w) = true)
    (evidence : G05LocalEvidence487) :
    G05HasOriginalModelEvidence487 p gd pos rel coords Allowed evidence r ↔
      G05ActualWireLocalModelEvidence492 p test r w evidence := by
  constructor
  · intro full model fits i row d token v atRow atSource verdict _ _
    have fact := full model fits i row d atRow atSource
    rw [verdict] at fact
    exact fact
  · intro own model fits i row d atRow atSource
    obtain ⟨other,e,seen,located,_,classified⟩ := exactReport.2.2 i
    have sameRow := Option.some.inj (seen.symm.trans atRow)
    subst other
    cases verdict : row.mark with
    | requiredCycle =>
      rwa [verdict] at classified
    | nonrecursive v =>
      obtain ⟨marked,decl,optionToken,knownRow,knownDecl,atToken,decoded⟩ :=
        g05_report_marks_depend_on_exact_local_tokens_not_default_classifications488
          p gd pos rel coords permit test checked i
      have theRow := Option.some.inj (knownRow.symm.trans atRow)
      subst marked
      have theDecl : decl = d := congrArg Prod.snd (Option.some.inj
        (((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr knownDecl).symm.trans
          ((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr atSource)))
      subst decl
      rw [verdict] at decoded
      obtain ⟨token,actual,replayed⟩ := decoded
      have current : w.localTokens[i.val]? = some (some token) := by rw [atToken,actual]
      exact own model fits i row d token v atRow atSource verdict current replayed

theorem g05_wire_soundness_can_use_local_evidence_for_only_the_actual_receipt492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {r : G05Report487 n} {w : G05FiniteWitness487 n}
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (meaning : G05LocalMeaning487)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v)
    (evidence : G05LocalEvidence487)
    (interpret : G05ActualWireLocalModelEvidence492 p test r w evidence)
    (accept : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr w) = true) :
    w.roots.map Checkpoint.which = coords ∧ G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r ∧
      G05HasOriginalModelEvidence487 p gd pos rel coords Allowed evidence r := by
  obtain ⟨roots,exactReport,_⟩ := g05_accepted_wire_is_sound_from_only_the_local_decoder_soundness_direction492
    Allowed scope meaning localSound (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) accept
  exact ⟨roots,exactReport,
    (g05_exact_accepted_wire_needs_model_evidence_only_at_its_present_local_tokens492
      Allowed meaning exactReport accept evidence).mpr interpret⟩

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
