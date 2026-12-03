import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectReference609

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5 PreHead
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def directImpl609 : Impl :=
  {parent (.named "azure") (.named "azure") with whereClause := none}

def actualDirect609 : File :=
  fileOf [.enum "azure" "color",.role labelRole,.impl directImpl609,.recursive loop,.call recLabelCall]

def rootAt609 (f : File) (i : Nat) : Entry :=
  (I116.authoredEntryAt f i).getD ⟨0,0,⟨0,0⟩,directImpl609⟩

theorem actual_direct_file_has_original_scope : SyntaxScope actualDirect609 := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem actual_direct_recursive_item_reaches_its_childless_source :
    ∃ p got, readDirectRoot actualDirect609.text.toByteArray 4 = some got ∧
      rosterOriginal actualDirect609.text.toByteArray 4 = some (p,[got.seat]) ∧
      ExactDirectRoot actualDirect609.text.toByteArray actualDirect609 4 recLabelCall p got ∧
      got.seat.implOwner = 2 := by
  let root := rootAt609 actualDirect609 2
  have pick : I116.sourceHeadPick actualDirect609 recLabelCall = some ⟨root,none⟩ := by decide
  obtain ⟨p,got,run,ready,ex,owner,_,_⟩ :=
    i116_original_no_child_selection_reaches_the_actual_guarded_declaration
      (authored_scope_has_exact_range actual_direct_file_has_original_scope)
      (show CallAt actualDirect609 4 recLabelCall from rfl) pick
  exact ⟨p,got,run,ready,ex,owner⟩

theorem actual_keep_recursive_item_reaches_the_same_childless_boundary :
    ∃ p got, readDirectRoot keepsRec.text.toByteArray 11 = some got ∧
      rosterOriginal keepsRec.text.toByteArray 11 = some (p,[got.seat]) ∧
      ExactDirectRoot keepsRec.text.toByteArray keepsRec 11 keepCall p got ∧
      got.seat.implOwner = 9 := by
  let root := rootAt609 keepsRec 9
  have pick : I116.sourceHeadPick keepsRec keepCall = some ⟨root,none⟩ := by decide
  obtain ⟨p,got,run,ready,ex,owner,_,_⟩ :=
    i116_original_no_child_selection_reaches_the_actual_guarded_declaration
      (authored_scope_has_exact_range recursive_contrasts_stay_in_scope.1)
      (show CallAt keepsRec 11 keepCall from rfl) pick
  exact ⟨p,got,run,ready,ex,owner⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless.Examples
