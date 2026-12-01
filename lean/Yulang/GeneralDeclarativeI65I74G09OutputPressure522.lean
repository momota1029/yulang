import Yulang.GeneralDeclarativeI65I74G09ThreeSourceFixture522
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 60000000
set_option maxRecDepth 53000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open WholeMerge517
open ResidualScope508 (decodeRowWrite509 actualWriteEquation509)
open CommonNominalFullCarrier (Ty Equivalent Subtype)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def g09GroundAt80Frame522 : AuthoredBodyFrame393 (g09Core522 false) (g09Seek522 false) :=
  ⟨1,g09GroundDecl522,rfl,by decide +kernel,unusedPlacement403,fun _ => point 1⟩
def g09SingleAt80Frame522 : AuthoredBodyFrame393 (g09Core522 false) (g09Seek522 false) :=
  ⟨2,g09SingleDecl522,rfl,by decide +kernel,unusedPlacement403,fun _ => point 1⟩

def g09MergedAt80Body522 : LiteralG08Body518 (g09State522 false) (g09Seek522 false) :=
  (readLiteralG08Body518 (g09PlainFrame522 false false) (g09MergedReady522 false).identified).get (by decide +kernel)
def g09GroundAt80Body522 : LiteralG08Body518 (g09State522 false) (g09Seek522 false) :=
  (readLiteralG08Body518 g09GroundAt80Frame522 (g09GroundReady522 false).identified).get (by decide +kernel)
def g09SingleAt80Body522 : LiteralG08Body518 (g09State522 false) (g09Seek522 false) :=
  (readLiteralG08Body518 g09SingleAt80Frame522 (g09SingleReady522 false).identified).get (by decide +kernel)

def g09OriginalRowAt80522 (b : LiteralG08Body518 (g09State522 false) (g09Seek522 false)) : RetainedEquation (g09State522 false) :=
  ⟨g09Seek522 false,b.frame,⟨0,by decide +kernel⟩,b.outputs ⟨0,by decide +kernel⟩⟩

theorem three_real_candidate_bodies_compute_their_different_actual_output_types_at_the_same_target522 :
    (g09OriginalRowAt80522 g09MergedAt80Body522).output.receipt.actualEquation (g09TripletModel522 false) =
      some (80,.exactEmpty) ∧
    (g09OriginalRowAt80522 g09GroundAt80Body522).output.receipt.actualEquation (g09TripletModel522 false) =
      some (80,.base .str) ∧
    (g09OriginalRowAt80522 g09SingleAt80Body522).output.receipt.actualEquation (g09TripletModel522 false) =
      some (80,.exactEmpty) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509,
    ← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509,
    ← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have w0 : (decodeRowWrite509 (g09OriginalRowAt80522 g09MergedAt80Body522)).typedRhs =
      .node 0 [8,1,1,1] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have w1 : (decodeRowWrite509 (g09OriginalRowAt80522 g09GroundAt80Body522)).typedRhs =
      .node 5 [10,Check408.baseCode .str] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have w2 : (decodeRowWrite509 (g09OriginalRowAt80522 g09SingleAt80Body522)).typedRhs =
      .node 0 [22,1,1,1] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  unfold actualWriteEquation509
  rw [w0,w1,w2]
  exact ⟨rfl,rfl,rfl⟩

private theorem the_empty_record_cannot_be_the_expected_string522 : ¬ Subtype .exactEmpty (.base .str) := by
  intro bad
  let env : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have impossible := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (bad 0)
    0 env (.base .str) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 env (.base .str) (.base .str) from rfl)
  exact impossible

private theorem a_record_writing_candidate_conflicts_with_the_actual_string_target522
    (b : LiteralG08Body518 (g09State522 false) (g09Seek522 false))
    (written : (g09OriginalRowAt80522 b).output.receipt.actualEquation (g09TripletModel522 false) =
      some (80,.exactEmpty)) :
    ¬ (g09OriginalRowAt80522 b).Means (g09TripletModel522 false) := by
  rintro ⟨a,actual,meaning⟩
  have exact := congrArg Prod.snd (Option.some.inj (actual.symm.trans written))
  change a = .exactEmpty at exact
  subst a
  exact the_empty_record_cannot_be_the_expected_string522 meaning.2

/-- A successful branch's hypothetical postwrite fit is not a reason
to elect it over the two other input matches. No writes occur in the
actual diagnostic, even though all three output bodies are available. -/
theorem even_the_only_body_that_would_fit_the_expected_output_cannot_win_the_three_way_choice522 :
    Fits (g09State522 false) (g09TripletModel522 false) ∧
    ¬ (g09OriginalRowAt80522 g09MergedAt80Body522).Means (g09TripletModel522 false) ∧
    (g09OriginalRowAt80522 g09GroundAt80Body522).Means (g09TripletModel522 false) ∧
    ¬ (g09OriginalRowAt80522 g09SingleAt80Body522).Means (g09TripletModel522 false) ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59] = true := by
  have actual := three_real_candidate_bodies_compute_their_different_actual_output_types_at_the_same_target522
  exact ⟨all_three_original_heads_use_one_real_source_model_even_with_an_associated_output_request522 false false,
    a_record_writing_candidate_conflicts_with_the_actual_string_target522 _ actual.1,
    ⟨.base .str,actual.2.1,eqv_refl _⟩,
    a_record_writing_candidate_conflicts_with_the_actual_string_target522 _ actual.2.2,
    actual_three_way_ambiguity_survives_the_reverse_original_order_and_output_target_change522.1⟩


theorem even_the_literal_compatible_ground_output_is_rejected_as_a_write_on_an_ambiguity_report522 :
    runG09Triplet522 false false .stableFileEnd [57,58,59]
      {X6Ambiguous417.report417 with writes := [decodeRowWrite509 (g09OriginalRowAt80522 g09GroundAt80Body522)]}
      = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
