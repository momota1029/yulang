import Yulang.GeneralDeclarativeI65I74G15ExistingSelectedForest529
import Yulang.GeneralDeclarativeI65I74G15SignedPreflight529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (frameWhereKids400)
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (PhysicalOriginalFrame509)
open GeneralDeclarativeWitnessTree349 (dictionaryForest)
open CommonRoleOutermostResolver (Tree Dictionary)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalDefault526
open OriginalElection524
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

theorem the_old_signed_G12_emission_provides_the_same_real_where_forest_for_G15_529
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p))
    (r : Checker408.Result) (ran : emitSignedAuthoredWhere526 read gd pos rel coords permit receipt frames = some r) :
    ∃ (seat : Seat524) (f : SelectedOutputFrame526 read seat) (ds : List Dictionary),
      ExactG10Winner524 read (gateOpenRoster519 p gd pos rel coords permit receipt) seat ∧
      r.tree = .selected f.frame.decl.id (dictionaryForest ds) ∧
      Nonempty (WhereForest priorCertifiedSelection529 (originalWhereSource526 frames).old.state
        (frameWhereKids400 f.frame) (dictionaryForest ds)) := by
  have e := (the_old_signed_guard_has_the_same_exact_original_mixed_output_report526
    read gd pos rel coords permit receipt frames r).mp ran
  have combined :=
    (the_complete_default_and_explicit_report_and_where_forest_reflect_the_original_typed_sources526
      read (gateOpenRoster519 p gd pos rel coords permit receipt) frames r).mpr e
  exact the_existing_G12_compiler_produces_an_exact_original_diagnostic_forest_for_G15_529
    read (gateOpenRoster519 p gd pos rel coords permit receipt) frames r combined

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
