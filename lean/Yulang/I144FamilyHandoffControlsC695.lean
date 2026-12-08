import Yulang.I144FamilyHandoffProofC695
import Yulang.I144FamilyFrontControlsC693

namespace Yulang.I144.C695.FamilyHandoff.Controls
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open Yulang.I143.C689

abbrev openRecord := C693.Structural.RecordGap.raw
abbrev openRecordProgram := C693.Structural.RecordGap.program
abbrev negative := C693.GenericFamily.Controls.negativeFamily

theorem current_record_receipt :
    ∃ r : Receipt openRecordProgram, FamilyHandoff.run openRecord = .resumed r ∧
      start openRecord = .deferred r.before ∧
      ∀ v out, Typed openRecordProgram v out ↔ r.plan.Up v out :=
  fixed_family openRecord C693.Structural.RecordGap.gap_inside.1

theorem negative_models_empty (v : Fin 1 → Common.Ty) (out)
    (p : C691.Scheme (Program.family (s := 1) negative)) : ¬ p.Up v out :=
  fun typed => C693.GenericFamily.Controls.negativeFamily_no_model v out
    (C695.view_sound _ _ _ _ typed)

def unbound : SymbolicEntry.Input 1 := ⟨[],.var 0⟩

theorem outside_replayed : FamilyHandoff.run (s := 1) unbound = .kept (.deferred (.family unbound)) :=
  out_of_f_keeps unbound (by decide)

end Yulang.I144.C695.FamilyHandoff.Controls
