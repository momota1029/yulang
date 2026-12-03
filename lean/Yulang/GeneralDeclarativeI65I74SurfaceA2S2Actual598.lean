import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Rows598

/-! A real source witness for both premises of the frozen S2 proposition.
The string and all expected output reservations and source coordinates
below come from the fixed production-CST fixture. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Actual598

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597 S2

set_option maxRecDepth 20000
set_option maxHeartbeats 650000

def originalText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"

def actualPrefix : Prefix := ⟨11,[.root 11 ⟨502,522⟩,.namedItem 11 0 ⟨0,15⟩,.recursiveRhs 10 ⟨"loop","n",⟨474,488⟩,"next","loop","n"⟩],[(41,40)],[0,1,2],[0],[],[⟨5,0,.implResult,58,⟨5,.implDecl,⟨134,197⟩,.implRhs,.typeExpression,.typeDecl,⟨155,170⟩,⟨166,170⟩,"rose"⟩,⟨166,170⟩⟩,⟨6,1,.implResult,60,⟨6,.implDecl,⟨199,265⟩,.implRhs,.typeExpression,.typeDecl,⟨221,237⟩,⟨232,237⟩,"azure"⟩,⟨232,237⟩⟩,⟨7,2,.whereResult,63,⟨7,.implDecl,⟨267,364⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩,⟨314,317⟩⟩,⟨7,2,.implResult,62,⟨7,.implDecl,⟨267,364⟩,.implRhs,.typeExpression,.typeDecl,⟨323,336⟩,⟨334,336⟩,"'r"⟩,⟨334,336⟩⟩]⟩

def callAnchor : Located Stmt := ⟨⟨490,522⟩,.call seedCall⟩

theorem actual_file_supplies_both_frozen_premises :
    AuthoredFile originalText.toByteArray positive ∧ CallAt positive 11 seedCall := by
  constructor
  · change AuthoredFile positive.text.toByteArray positive
    exact authored_scope_has_exact_range positive_actual_canonical_grammar
  · exact positive_call_at_11

theorem genuine_source_is_nonempty_and_positive_after_selection :
    originalText.toByteArray.size = 523 ∧ actualPrefix.rows.length = 3 ∧
    actualPrefix.reservations.length = 4 ∧
    ∃ s a, I116.SourceAccepts positive seedCall s a ∧ a.whereDone.isSome := by
  refine ⟨rfl,rfl,rfl,I116.Examples.sparePick,I116.Examples.spareAfter,?_⟩
  exact ⟨rfl,by decide⟩

theorem original_seed_call_produces_parser_observed_typed_prefix :
    lowerOriginal originalText.toByteArray 11 = some actualPrefix := by
  let p : LexicalTransfer := ⟨positive,rowFrames positive.rows,expectedRawOrder positive⟩
  have hp : recoverLexicalTransfer originalText.toByteArray = some p :=
    recoverLexicalTransfer_iff_original_reference.mpr ⟨actual_file_supplies_both_frozen_premises.1,rfl,rfl⟩
  apply lowerOriginal_iff_exact_original_ingress.mpr
  exact ⟨p,callAnchor,seedCall,hp,rfl,rfl,rfl⟩

theorem genuine_lowered_prefix_satisfies_all_reference_clauses :
    ExactPrefix positive 11 seedCall actualPrefix := by
  let p : LexicalTransfer := ⟨positive,rowFrames positive.rows,expectedRawOrder positive⟩
  have computed : makePrefix p 11 callAnchor seedCall = actualPrefix := rfl
  refine ⟨rfl,⟨callAnchor,rfl,rfl,rfl⟩,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro e
    rw [←computed]
    exact ordinary_edges_match_written_one_way_recursion_and_item_aliases p 11 callAnchor seedCall e
  · intro r hr
    exact reference_reservations_never_use_old_input_and_match_written_site positive_call_at_11
      (show r ∈ sourceReservations positive from hr)
  · intro x hx y hy eq
    exact reference_reservations_separate_actual_source_keys
      (show x ∈ sourceReservations positive from hx)
      (show y ∈ sourceReservations positive from hy) eq

theorem frozen_s2_is_applied_to_the_genuine_positive_source
    (goal : ScopedS2OrdinarySourceLowering598) :
    ∃ p, lowerOriginal originalText.toByteArray 11 = some p ∧
      ExactPrefix positive 11 seedCall p :=
  goal _ _ _ _ actual_file_supplies_both_frozen_premises.1 actual_file_supplies_both_frozen_premises.2

theorem actual_seed_checks_the_complete_written_prefix :
    checkPrefix originalText.toByteArray 11 actualPrefix = true :=
  checkPrefix_iff_output_of_the_same_original_bytes.mpr original_seed_call_produces_parser_observed_typed_prefix

theorem source_certificates_reject_an_injected_prewriting_selection_step :
    checkPrefix originalText.toByteArray 11
      {actualPrefix with preSteps := [.selected 7 2]} = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have h' := checkPrefix_iff_output_of_the_same_original_bytes.mp h
  rw [original_seed_call_produces_parser_observed_typed_prefix] at h'
  exact (by decide : actualPrefix.preSteps ≠ [.selected 7 2])
    (congrArg Prefix.preSteps (Option.some.inj h'))

theorem source_certificates_reject_reordered_original_equation_addresses :
    checkPrefix originalText.toByteArray 11
      {actualPrefix with eqAddresses := [0,2,1]} = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have h' := checkPrefix_iff_output_of_the_same_original_bytes.mp h
  rw [original_seed_call_produces_parser_observed_typed_prefix] at h'
  exact (by decide : actualPrefix.eqAddresses ≠ [0,2,1])
    (congrArg Prefix.eqAddresses (Option.some.inj h'))

theorem verified_concrete_where_rhs_stays_attached_to_its_original_body :
    ∃ res ∈ actualPrefix.reservations, res.kind = .whereResult ∧ res.source = 7 ∧
      res.implOrdinal = 2 ∧ res.id = 63 ∧ res.raw = ⟨314,317⟩ ∧
      rawSpelling res.mark = " 'r" := by
  exact ⟨(actualPrefix.reservations[2]'(by decide)),by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Actual598
