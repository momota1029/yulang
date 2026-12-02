import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Lineage595

/-! Actual C594 packet plus byte and same-spelling controls. All claims
concern S1 lexical ownership; even the duplicate-impl source remains
in scope without implying a positive method selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Actual

open SurfaceA2Goal594
open SurfaceA2Goal594.Actual
open SurfaceA2Goal594.I116.Examples

def withUnicode : File :=
  fileOf <| (rows (.outVar "r") (.outVar "r") seedCall).map fun r =>
     match r with
     | .impl d => .impl (if d == seedImpl then {d with body := "雪🙂"} else d)
     | _ => r

def duplicateParent : File :=
  let ss := rows (.outVar "r") (.outVar "r") seedCall
  fileOf (ss.take 8 ++ [.impl (parent (.outVar "r") (.outVar "r"))] ++ ss.drop 8)

def fixtures : List (String × File) :=
  [("seed-capture.yu",positive),("stone-release.yu",releaseStone),
   ("closed-match.yu",checkRose),("same-head-mismatch.yu",wrongAzure),
   ("keep-rec.yu",keepsRec),("inspect-rec.yu",inspectsRec),
   ("ambiguous-output.yu",ambiguous),("spare-no-impl.yu",noImpl),
   ("spare-wrong-head.yu",wrongHead),("spare-right-head.yu",rightHead),
   ("unicode-before-owner.yu",withUnicode),("duplicate-parent.yu",duplicateParent)]

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem unicode_control_scoped : SyntaxScope withUnicode := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem repeated_parent_control_scoped : SyntaxScope duplicateParent := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem fixture_keeps_syntax_scope {e : String × File} (loc : e ∈ fixtures) :
    SyntaxScope e.2 := by
  simp only [fixtures,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst e
  · exact positive_actual_canonical_grammar
  · exact release_actual_canonical_grammar
  · exact literal_match_and_mismatch_stay_in_scope.1
  · exact literal_match_and_mismatch_stay_in_scope.2
  · exact recursive_contrasts_stay_in_scope.1
  · exact recursive_contrasts_stay_in_scope.2
  · exact input_rivals_with_different_output_stay_in_scope
  · exact spare_controls_well_scoped.1
  · exact spare_controls_well_scoped.2.1
  · exact spare_controls_well_scoped.2.2
  · exact unicode_control_scoped
  · exact repeated_parent_control_scoped

theorem every_emitted_fixture_origin_is_exact {e : String × File} {m : Mark}
    (scope : e ∈ fixtures) (h : m ∈ emitOrigins e.2) :
    ExactOrigin e.2 m := by
  have src := (emit_origins_membership_iff _ _).mp h
  exact ⟨src,source_origin_reads_original_bytes (fixture_keeps_syntax_scope scope) src⟩

def findMark (f : File) (i : Nat) (site : Site) : Option Mark :=
  (emitOrigins f).find? fun m => decide (m.owner = i ∧ m.site = site)

private def vacant : Mark :=
  ⟨0,.roleDecl,⟨0,0⟩,.roleField,.typeDecl,.statement,⟨0,0⟩,⟨0,0⟩,""⟩

def twinLeft : Mark := (findMark duplicateParent 7 .whereRhs).getD vacant
def twinRight : Mark := (findMark duplicateParent 8 .whereRhs).getD vacant

theorem twin_original_tokens_have_distinct_physical_parents :
    twinLeft.token = "'r" ∧ twinRight.token = "'r" ∧
    twinLeft.owner = 7 ∧ twinRight.owner = 8 ∧ twinLeft.ownerSpan ≠ twinRight.ownerSpan ∧
    twinLeft.enclosure ≠ twinRight.enclosure ∧ twinLeft.span ≠ twinRight.span ∧
    twinLeft.parent = .typeNamedArgument ∧ twinRight.parent = .typeNamedArgument := by decide

theorem both_twins_are_valid_original_marks :
    checkOrigin duplicateParent twinLeft = true ∧ checkOrigin duplicateParent twinRight = true := by
  have left : twinLeft ∈ emitOrigins duplicateParent := by decide
  have right : twinRight ∈ emitOrigins duplicateParent := by decide
  rw [check_origin_iff_source_when_scoped repeated_parent_control_scoped,
    check_origin_iff_source_when_scoped repeated_parent_control_scoped]
  exact ⟨(emit_origins_membership_iff _ _).mp left,(emit_origins_membership_iff _ _).mp right⟩

/-- None of these mutations changes the bytes of the original field.
Changing only copy metadata is nevertheless insufficient. -/
theorem authentic_token_cannot_borrow_another_parent :
    checkOrigin duplicateParent {twinLeft with owner := twinRight.owner} = false ∧
    checkOrigin duplicateParent {twinLeft with ownerSpan := twinRight.ownerSpan} = false ∧
    checkOrigin duplicateParent {twinLeft with enclosure := twinRight.enclosure} = false ∧
    checkOrigin duplicateParent {twinLeft with node := .typeDecl} = false ∧
    checkOrigin duplicateParent {twinLeft with parent := .typeCallTail} = false ∧
    checkOrigin duplicateParent {twinLeft with span := twinRight.span} = false := by decide

def asciiRhs : Mark := (findMark positive 7 .whereRhs).getD vacant
def unicodeRhs : Mark := (findMark withUnicode 7 .whereRhs).getD vacant
def unicodeArg : Mark := (findMark withUnicode 7 .whereArg).getD vacant

theorem unicode_prefix_changes_byte_offsets_not_logical_owner :
    asciiRhs.owner = 7 ∧ unicodeRhs.owner = 7 ∧
    asciiRhs.span = ⟨315,317⟩ ∧ unicodeRhs.span = ⟨318,320⟩ ∧
    unicodeRhs.enclosure = unicodeArg.span ∧ unicodeArg.span = ⟨312,320⟩ ∧
    unicodeRhs.token = asciiRhs.token ∧ unicodeRhs.token = "'r" ∧
    withUnicode.text.utf8ByteSize = positive.text.utf8ByteSize+3 := by decide

theorem unicode_actual_rhs_has_checked_lexical_parent :
    ∃ m, ExactOrigin withUnicode m ∧ m.owner = 7 ∧ m.site = .whereArg ∧
      m.span = unicodeRhs.enclosure ∧ m = unicodeArg := by
  have src := (emit_origins_membership_iff withUnicode unicodeRhs).mp (by decide)
  obtain ⟨m,ex,own,_,tag,sp⟩ :=
    exact_origin_has_parent unicode_control_scoped src (k:=.whereArg) (by decide)
  have asrc := (emit_origins_membership_iff withUnicode unicodeArg).mp (by decide)
  have eq : m = unicodeArg :=
    origins_unique_at_owner_and_site ex.1 asrc (own.trans (by decide)) (tag.trans (by decide))
  exact ⟨m,ex,own.trans (by decide),tag,sp,eq⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Actual
