import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Actual599

/-! The ordinary certificate is a projection from each original
file, not a hash or an authentication of every original byte. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ProjectionActual599

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1.File596 S2 S2.Actual599

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def bodyEditedText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"reed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].label ()\n"

def bodyEditedStmts : List Stmt :=
  let original := rows (.outVar "r") (.outVar "r") seedCall
  original.take 5 ++ [.impl {seedImpl with body := "reed"}] ++ original.drop 6

def bodyEditedFile : File := fileOf bodyEditedStmts

def bodyAnchor : SurfaceA1Goal570.Located Stmt := ⟨⟨490,522⟩,.call seedCall⟩

theorem irrelevant_edited_body_is_a_genuine_different_authored_input :
    AuthoredFile bodyEditedText.toByteArray bodyEditedFile ∧
    bodyEditedText.toByteArray ≠ S2.Actual598.originalText.toByteArray := by
  have sc : SyntaxScope bodyEditedFile := (syntaxScope_fileOf_iff_grammar bodyEditedStmts).mpr (by decide)
  have ed : AuthoredFile bodyEditedText.toByteArray bodyEditedFile := by
    change AuthoredFile bodyEditedFile.text.toByteArray bodyEditedFile
    exact authored_scope_has_exact_range sc
  refine ⟨ed,?_⟩
  intro other
  have old := S2.Actual598.actual_file_supplies_both_frozen_premises.1
  have moved : AuthoredFile S2.Actual598.originalText.toByteArray bodyEditedFile := other ▸ ed
  have got := Option.some.inj ((authoredAssociatedDecoderComplete moved).symm.trans
    (authoredAssociatedDecoderComplete old))
  have atBody := congrArg (fun f => atStmt f 5) got
  have bodyOnly :
      some (Stmt.impl {seedImpl with body := "reed"}) = some (Stmt.impl seedImpl) := atBody
  have bad := congrArg Impl.body (Stmt.impl.inj (Option.some.inj bodyOnly))
  exact (by decide : "reed" ≠ "seed") bad

theorem same_ordinary_certificate_from_two_different_original_files :
    bodyEditedText.toByteArray ≠ S2.Actual598.originalText.toByteArray ∧
    checkPrefix S2.Actual598.originalText.toByteArray 11 S2.Actual598.actualPrefix = true ∧
    checkPrefix bodyEditedText.toByteArray 11 S2.Actual598.actualPrefix = true := by
  have w := irrelevant_edited_body_is_a_genuine_different_authored_input
  refine ⟨w.2,S2.Actual598.actual_seed_checks_the_complete_written_prefix,?_⟩
  exact (reference_fixture_is_verified_without_a_selection_premise w.1
    (q:=11) (s:=bodyAnchor) (r:=S2.Actual598.actualPrefix) rfl rfl rfl).2.1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ProjectionActual599
