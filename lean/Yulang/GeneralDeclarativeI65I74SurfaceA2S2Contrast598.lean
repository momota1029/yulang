import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598

/-! Matched and mismatched actual files differ only in one equal-width
expected associated-result token. Both lower before selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Contrast598

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597 S2

set_option maxRecDepth 20000
set_option maxHeartbeats 850000

def commonBefore : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum jade = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = jade\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = "
def commonAfter : String := ")\n    type out = rose\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"
def matchedText : String := (commonBefore ++ "rose") ++ commonAfter
def mismatchedText : String := (commonBefore ++ "jade") ++ commonAfter

def contrastFile (name : String) : File := fileOf
  [.enum "seed" "one",.enum "stone" "pebble",.enum "rose" "flower",.enum "jade" "color",
    .role labelRole,.impl seedImpl,.impl {stoneImpl with output := some ⟨"out",.named "jade"⟩},
    .impl (parent (.named name) (.named "rose")),.role keepRole,.impl keepImpl,
    .recursive loop,.call seedCall]

def contrastAnchor : Located Stmt := ⟨⟨492,524⟩,.call seedCall⟩

def contrastPrefix (expected : String) : Prefix :=
  let f := contrastFile expected
  makePrefix ⟨f,rowFrames f.rows,expectedRawOrder f⟩ 11 contrastAnchor seedCall

theorem actual_source_differs_only_in_the_expected_result_token :
    matchedText = (commonBefore ++ "rose") ++ commonAfter ∧
    mismatchedText = (commonBefore ++ "jade") ++ commonAfter ∧
    "rose".utf8ByteSize = "jade".utf8ByteSize := ⟨rfl,rfl,rfl⟩

private theorem syntax_has_prefix {b : ByteArray} {n : String}
    (auth : AuthoredFile b (contrastFile n))
    (anchor : (contrastFile n).rows[11]? = some contrastAnchor) :
    lowerOriginal b 11 = some (contrastPrefix n) := by
  let f := contrastFile n
  let p : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
  have lex : recoverLexicalTransfer b = some p :=
    recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
  exact lowerOriginal_iff_exact_original_ingress.mpr
    ⟨p,contrastAnchor,seedCall,lex,anchor,rfl,rfl⟩

theorem both_matched_and_later_mismatched_sources_lower_before_any_selection :
    lowerOriginal matchedText.toByteArray 11 = some (contrastPrefix "rose") ∧
    lowerOriginal mismatchedText.toByteArray 11 = some (contrastPrefix "jade") := by
  constructor
  · apply (syntax_has_prefix (n := "rose"))
    · change AuthoredFile (contrastFile "rose").text.toByteArray (contrastFile "rose")
      exact authored_scope_has_exact_range (by decide)
    · rfl
  · apply (syntax_has_prefix (n := "jade"))
    · change AuthoredFile (contrastFile "jade").text.toByteArray (contrastFile "jade")
      exact authored_scope_has_exact_range (by decide)
    · rfl

def ordinaryEqual (p q : Prefix) : Prop :=
  p.callOwner = q.callOwner ∧ p.rows = q.rows ∧ p.equations = q.equations ∧
  p.edges = q.edges ∧ p.eqAddresses = q.eqAddresses ∧
  p.edgeAddresses = q.edgeAddresses ∧ p.preSteps = q.preSteps

theorem changing_only_written_expected_result_preserves_the_whole_ordinary_prefix :
    ordinaryEqual (contrastPrefix "rose") (contrastPrefix "jade") ∧
    (contrastPrefix "rose").reservations.map (fun r => (r.source,r.kind,r.id)) =
      (contrastPrefix "jade").reservations.map (fun r => (r.source,r.kind,r.id)) ∧
    (contrastPrefix "rose").reservations ≠ (contrastPrefix "jade").reservations := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,by decide⟩

def pickedOrdinals (f : File) : Option (Nat × Option Nat) :=
  (I116.sourceHeadPick f seedCall).map fun p => (p.root.ordinal,p.child.map Entry.ordinal)

theorem same_head_ordinals_then_one_later_output_mismatch :
    pickedOrdinals (contrastFile "rose") = some (2,some 0) ∧
    pickedOrdinals (contrastFile "jade") = some (2,some 0) ∧
    (∃ s a, I116.sourceOutcome (contrastFile "rose") seedCall = .accepted s a) ∧
    (∃ s, I116.sourceOutcome (contrastFile "jade") seedCall = .outputMismatch s "rose" "jade") := by
  exact ⟨rfl,rfl,
    ⟨Actual.actualPick (contrastFile "rose") seedCall,
      Actual.actualAfter (contrastFile "rose") seedCall,rfl⟩,
    ⟨Actual.actualPick (contrastFile "jade") seedCall,rfl⟩⟩

theorem the_other_outcome_cannot_reuse_the_same_complete_prefix_certificate :
    checkPrefix mismatchedText.toByteArray 11 (contrastPrefix "rose") = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have h' := checkPrefix_iff_output_of_the_same_original_bytes.mp h
  rw [both_matched_and_later_mismatched_sources_lower_before_any_selection.2] at h'
  have eq := congrArg Prefix.reservations (Option.some.inj h')
  exact changing_only_written_expected_result_preserves_the_whole_ordinary_prefix.2.2 eq.symm

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Contrast598
