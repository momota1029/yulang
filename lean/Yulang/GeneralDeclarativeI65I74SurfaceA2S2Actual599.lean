import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Readback599
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Actual598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2WidthActual598

/-! The reviewed original CST projection supplies concrete certificate
records. These apply the closed S2 statement to genuine authored calls
and to controls that are not positive selection traces. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Actual599

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597 S2

set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def keepText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].keep ()\n"
def keepObserved : Prefix := ⟨11,[.root 11 ⟨502,518⟩,.recursiveRhs 10 ⟨"loop","n",⟨474,488⟩,"next","loop","n"⟩],[(41,40),(40,47),(47,40)],[0,1],[0,1,2],[],[⟨5,0,.implResult,58,⟨5,.implDecl,⟨134,197⟩,.implRhs,.typeExpression,.typeDecl,⟨155,170⟩,⟨166,170⟩,"rose"⟩,⟨166,170⟩⟩,⟨6,1,.implResult,60,⟨6,.implDecl,⟨199,265⟩,.implRhs,.typeExpression,.typeDecl,⟨221,237⟩,⟨232,237⟩,"azure"⟩,⟨232,237⟩⟩,⟨7,2,.whereResult,63,⟨7,.implDecl,⟨267,364⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩,⟨314,317⟩⟩,⟨7,2,.implResult,62,⟨7,.implDecl,⟨267,364⟩,.implRhs,.typeExpression,.typeDecl,⟨323,336⟩,⟨334,336⟩,"'r"⟩,⟨334,336⟩⟩]⟩

def inspectText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].label ()\n"
def inspectObserved : Prefix := ⟨11,[.root 11 ⟨502,519⟩,.recursiveRhs 10 ⟨"loop","n",⟨474,488⟩,"next","loop","n"⟩],[(41,40),(40,47),(47,40)],[0,1],[0,1,2],[],[⟨5,0,.implResult,58,⟨5,.implDecl,⟨134,197⟩,.implRhs,.typeExpression,.typeDecl,⟨155,170⟩,⟨166,170⟩,"rose"⟩,⟨166,170⟩⟩,⟨6,1,.implResult,60,⟨6,.implDecl,⟨199,265⟩,.implRhs,.typeExpression,.typeDecl,⟨221,237⟩,⟨232,237⟩,"azure"⟩,⟨232,237⟩⟩,⟨7,2,.whereResult,63,⟨7,.implDecl,⟨267,364⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩,⟨314,317⟩⟩,⟨7,2,.implResult,62,⟨7,.implDecl,⟨267,364⟩,.implRhs,.typeExpression,.typeDecl,⟨323,336⟩,⟨334,336⟩,"'r"⟩,⟨334,336⟩⟩]⟩

def twinText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"
def twinObserved : Prefix := ⟨12,[.root 12 ⟨601,621⟩,.namedItem 12 0 ⟨0,15⟩,.recursiveRhs 11 ⟨"loop","n",⟨573,587⟩,"next","loop","n"⟩],[(45,44)],[0,1,2],[0],[],[⟨5,0,.implResult,62,⟨5,.implDecl,⟨134,197⟩,.implRhs,.typeExpression,.typeDecl,⟨155,170⟩,⟨166,170⟩,"rose"⟩,⟨166,170⟩⟩,⟨6,1,.implResult,64,⟨6,.implDecl,⟨199,265⟩,.implRhs,.typeExpression,.typeDecl,⟨221,237⟩,⟨232,237⟩,"azure"⟩,⟨232,237⟩⟩,⟨7,2,.whereResult,67,⟨7,.implDecl,⟨267,364⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩,⟨314,317⟩⟩,⟨7,2,.implResult,66,⟨7,.implDecl,⟨267,364⟩,.implRhs,.typeExpression,.typeDecl,⟨323,336⟩,⟨334,336⟩,"'r"⟩,⟨334,336⟩⟩,⟨8,3,.whereResult,69,⟨8,.implDecl,⟨366,463⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨408,416⟩,⟨414,416⟩,"'r"⟩,⟨413,416⟩⟩,⟨8,3,.implResult,68,⟨8,.implDecl,⟨366,463⟩,.implRhs,.typeExpression,.typeDecl,⟨422,435⟩,⟨433,435⟩,"'r"⟩,⟨433,435⟩⟩]⟩

def plainText : String := "enum seed = one\n\nenum stone = pebble\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy result0 = [seed::one].keep ()\n"
def plainObserved : Prefix := ⟨4,[.root 4 ⟨141,160⟩,.namedItem 4 0 ⟨0,15⟩],[],[0,1],[],[],[]⟩

theorem reference_fixture_is_verified_without_a_selection_premise
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Located Stmt} {r : Prefix}
    (auth : AuthoredFile b f) (loc : f.rows[q]? = some s) (tag : s.value = .call c)
    (projected : r = writtenPrefixRecord f q c s) :
    lowerOriginal b q = some r ∧ checkPrefix b q r = true ∧
      auditOriginalPrefix b q r = .exact ∧ ExactPrefix f q c r := by
  have checked := untrusted_prefix_certificate_iff_whole_written_reference.mpr
    ⟨f,c,s,auth,loc,tag,projected⟩
  have call : CallAt f q c := by simp [CallAt,atStmt,loc,tag]
  exact ⟨checkPrefix_iff_output_of_the_same_original_bytes.mp checked,checked,
    audit_original_exact_iff_existing_check.mpr checked,
    (original_check_iff_independent_exact_prefix auth call).mp checked⟩

theorem actual_named_source_uses_the_closed_frozen_theorem :
    ∃ p, lowerOriginal S2.Actual598.originalText.toByteArray 11 = some p ∧
      ExactPrefix positive 11 seedCall p :=
  S2.Actual598.frozen_s2_is_applied_to_the_genuine_positive_source
    unchanged_scoped_s2_ordinary_source_lowering_holds

def keepAnchor : Located Stmt := ⟨⟨490,518⟩,.call keepCall⟩
def inspectAnchor : Located Stmt := ⟨⟨490,519⟩,.call recLabelCall⟩

theorem actual_recursive_sources_satisfy_every_frozen_premise :
    AuthoredFile keepText.toByteArray keepsRec ∧ CallAt keepsRec 11 keepCall ∧
      AuthoredFile inspectText.toByteArray inspectsRec ∧ CallAt inspectsRec 11 recLabelCall := by
  refine ⟨?_,rfl,?_,rfl⟩
  · change AuthoredFile keepsRec.text.toByteArray keepsRec
    exact authored_scope_has_exact_range recursive_contrasts_stay_in_scope.1
  · change AuthoredFile inspectsRec.text.toByteArray inspectsRec
    exact authored_scope_has_exact_range recursive_contrasts_stay_in_scope.2

theorem both_actual_recursive_calls_use_the_closed_frozen_theorem :
    (∃ p, lowerOriginal keepText.toByteArray 11 = some p ∧ ExactPrefix keepsRec 11 keepCall p) ∧
    (∃ p, lowerOriginal inspectText.toByteArray 11 = some p ∧ ExactPrefix inspectsRec 11 recLabelCall p) := by
  obtain ⟨ka,kc,ia,ic⟩ := actual_recursive_sources_satisfy_every_frozen_premise
  exact ⟨unchanged_scoped_s2_ordinary_source_lowering_holds _ _ _ _ ka kc,
    unchanged_scoped_s2_ordinary_source_lowering_holds _ _ _ _ ia ic⟩

theorem actual_recursive_reports_are_exact_even_without_a_positive_selection_trace :
    auditOriginalPrefix keepText.toByteArray 11 keepObserved = .exact ∧
    auditOriginalPrefix inspectText.toByteArray 11 inspectObserved = .exact ∧
    keepObserved.edges = [(41,40),(40,47),(47,40)] ∧
    inspectObserved.edges = keepObserved.edges ∧
    I116.sourceOutcome inspectsRec recLabelCall = .noPositiveTrace := by
  have a := actual_recursive_sources_satisfy_every_frozen_premise
  have keep := reference_fixture_is_verified_without_a_selection_premise
    a.1 (s:=keepAnchor) (r:=keepObserved) rfl rfl rfl
  have inspect := reference_fixture_is_verified_without_a_selection_premise
    a.2.2.1 (s:=inspectAnchor) (r:=inspectObserved) rfl rfl rfl
  exact ⟨keep.2.2.1,inspect.2.2.1,rfl,rfl,rfl⟩

def twinStmts : List Stmt :=
  let rs := rows (.outVar "r") (.outVar "r") seedCall
  rs.take 8 ++ [.impl (parent (.outVar "r") (.outVar "r"))] ++ rs.drop 8

def twinFile : File := fileOf twinStmts
def twinAnchor : Located Stmt := ⟨⟨589,621⟩,.call seedCall⟩

theorem actual_duplicate_parent_call_has_raw_prefix_but_no_unique_head_trace :
    checkPrefix twinText.toByteArray 12 twinObserved = true ∧
    auditOriginalPrefix twinText.toByteArray 12 twinObserved = .exact ∧
    I116.sourceHeadPick twinFile seedCall = none ∧ twinObserved.reservations.length = 6 := by
  have scope : SyntaxScope twinFile := (syntaxScope_fileOf_iff_grammar twinStmts).mpr (by decide)
  have auth : AuthoredFile twinText.toByteArray twinFile := by
    change AuthoredFile twinFile.text.toByteArray twinFile
    exact authored_scope_has_exact_range scope
  have a := reference_fixture_is_verified_without_a_selection_premise
    auth (q:=12) (s:=twinAnchor) (r:=twinObserved) rfl rfl rfl
  exact ⟨a.2.1,a.2.2.1,rfl,rfl⟩

def plainCall : Call := ⟨"result0",.variant "seed" "one","keep"⟩
def plainStmts : List Stmt :=
  [.enum "seed" "one",.enum "stone" "pebble",.role keepRole,
    .impl {keepImpl with body := "kept"},.call plainCall]
def plainFile : File := fileOf plainStmts
def plainAnchor : Located Stmt := ⟨⟨128,160⟩,.call plainCall⟩

theorem actual_no_output_call_has_nonempty_raw_equations_and_no_reservations :
    checkPrefix plainText.toByteArray 4 plainObserved = true ∧
    plainObserved.equations.length = 2 ∧ plainObserved.edges = [] ∧
    plainObserved.reservations = [] := by
  have scope : SyntaxScope plainFile := (syntaxScope_fileOf_iff_grammar plainStmts).mpr (by decide)
  have auth : AuthoredFile plainText.toByteArray plainFile := by
    change AuthoredFile plainFile.text.toByteArray plainFile
    exact authored_scope_has_exact_range scope
  have a := reference_fixture_is_verified_without_a_selection_premise
    auth (q:=4) (s:=plainAnchor) (r:=plainObserved) rfl rfl rfl
  exact ⟨a.2.1,rfl,rfl,rfl⟩

theorem late_mismatch_still_has_exact_original_certificate :
    auditOriginalPrefix S2.WidthActual598.longText.toByteArray 11 S2.WidthActual598.longPrefix = .exact ∧
      ∃ s, I116.sourceOutcome wrongAzure seedCall = .outputMismatch s "rose" "azure" := by
  refine ⟨audit_original_exact_iff_existing_check.mpr
    (checkPrefix_iff_output_of_the_same_original_bytes.mpr
      S2.WidthActual598.actual_original_bytes_lower_to_the_two_parser_observed_physical_prefixes.2),
    Actual.actualPick wrongAzure seedCall,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Actual599
