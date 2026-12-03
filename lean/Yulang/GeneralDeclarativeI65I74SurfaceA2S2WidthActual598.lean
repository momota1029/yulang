import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Erasure598

/-! Nonvacuous source-width control: an expected literal can change
UTF-8 offsets and the output receipt without changing logical input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.WidthActual598

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597 S2

set_option maxRecDepth 20000
set_option maxHeartbeats 850000

def shortText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = rose)\n    type out = rose\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"
def longText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = azure)\n    type out = rose\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"

theorem actual_width_pair_supplies_every_projection_premise :
    AuthoredFile shortText.toByteArray checkRose ∧ AuthoredFile longText.toByteArray wrongAzure ∧
    CallAt checkRose 11 seedCall ∧ CallAt wrongAzure 11 seedCall ∧
    ordinaryShapeOf checkRose = ordinaryShapeOf wrongAzure ∧ seedCall.operand = seedCall.operand := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩
  · change AuthoredFile checkRose.text.toByteArray checkRose
    exact authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.1
  · change AuthoredFile wrongAzure.text.toByteArray wrongAzure
    exact authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2

theorem unchanged_logical_prefix_theorem_is_applied_to_actual_width_change :
    ∃ x y, lowerOriginal shortText.toByteArray 11 = some x ∧
      lowerOriginal longText.toByteArray 11 = some y ∧
      x.equations = y.equations ∧ x.edges = y.edges ∧
      x.eqAddresses = y.eqAddresses ∧ x.edgeAddresses = y.edgeAddresses ∧
      x.preSteps = [] ∧ y.preSteps = [] := by
  obtain ⟨a,b,c,d,e,f⟩ := actual_width_pair_supplies_every_projection_premise
  exact two_original_files_with_the_same_ordinary_shape_have_the_same_logical_prefix a b c d e f

def widthTransfer (f : File) : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
def shortAnchor : Located Stmt := ⟨⟨494,526⟩,.call seedCall⟩
def longAnchor : Located Stmt := ⟨⟨495,527⟩,.call seedCall⟩
def shortPrefix : Prefix := makePrefix (widthTransfer checkRose) 11 shortAnchor seedCall
def longPrefix : Prefix := makePrefix (widthTransfer wrongAzure) 11 longAnchor seedCall

theorem actual_original_bytes_lower_to_the_two_parser_observed_physical_prefixes :
    lowerOriginal shortText.toByteArray 11 = some shortPrefix ∧
    lowerOriginal longText.toByteArray 11 = some longPrefix := by
  have a := actual_width_pair_supplies_every_projection_premise
  refine ⟨lowerOriginal_iff_exact_original_ingress.mpr ⟨widthTransfer checkRose,shortAnchor,
    seedCall,?_,rfl,rfl,rfl⟩,lowerOriginal_iff_exact_original_ingress.mpr
    ⟨widthTransfer wrongAzure,longAnchor,seedCall,?_,rfl,rfl,rfl⟩⟩
  · exact recoverLexicalTransfer_iff_original_reference.mpr ⟨a.1,rfl,rfl⟩
  · exact recoverLexicalTransfer_iff_original_reference.mpr ⟨a.2.1,rfl,rfl⟩

theorem actual_width_change_preserves_slot_number_but_moves_the_later_call_span :
    shortPrefix.rows[0]? = some (.root 11 ⟨506,526⟩) ∧
    longPrefix.rows[0]? = some (.root 11 ⟨507,527⟩) ∧
    (shortPrefix.reservations[2]?).map Reservation.raw = some ⟨314,319⟩ ∧
    (longPrefix.reservations[2]?).map Reservation.raw = some ⟨314,320⟩ ∧
    (shortPrefix.reservations[2]?).map Reservation.id = some 63 ∧
    (longPrefix.reservations[2]?).map Reservation.id = some 63 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_width_change_rejects_the_old_certificate_even_with_equal_logical_rows :
    checkPrefix longText.toByteArray 11 shortPrefix = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have h' := checkPrefix_iff_output_of_the_same_original_bytes.mp h
  rw [actual_original_bytes_lower_to_the_two_parser_observed_physical_prefixes.2] at h'
  have heads := congrArg (fun p : Prefix => p.rows[0]?) (Option.some.inj h')
  have moved := actual_width_change_preserves_slot_number_but_moves_the_later_call_span
  rw [moved.2.1,moved.1] at heads
  cases heads


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.WidthActual598
