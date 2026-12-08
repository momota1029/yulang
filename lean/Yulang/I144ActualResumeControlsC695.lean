import Yulang.I144ActualResumeProofC695

namespace Yulang.I144.C695.Controls
open C690.Fragment (Program F)
open C690.Interface (Residual Typed Admissible)
open Yulang.I142.C677 (Input)

abbrev invariant := C694.FinitePreview.Controls.invariant
abbrev arrow := C694.FinitePreview.Controls.unsplitInput
abbrev unsupported := C694.Mixed.Controls.Excluded
abbrev earlyReturned := C694.Mixed.Controls.raw
abbrev contradictionCall := C694.Controls.badCall

def beforeTag (i : Input s) : String := (legacy (Program.ground (n := 1) i)).label

def afterTag (i : Input s) : String :=
  match run (Program.ground (n := 1) i) with
  | .kept _ => "kept"
  | .certificate _ => "certificate"
  | .resumed _ => "resumed"

def origin (i : Input s) : Option (Residual (Program.ground (n := 1) i)) :=
  match legacy (Program.ground (n := 1) i) with
  | .deferred r => some r
  | _ => none

theorem origin_readback (i : Input s) (r : Residual (Program.ground (n := 1) i))
    (h : origin i = some r) : legacy (Program.ground (n := 1) i) = .deferred r := by
  unfold origin at h
  split at h
  · obtain rfl := Option.some.inj h
    assumption
  · contradiction

theorem no_after_retained_is_denied (i : Input s)
    (r : Residual (Program.ground (n := 1) i))
    (found : (run (Program.ground (n := 1) i)).remaining = some r) :
    (run (Program.ground (n := 1) i)).rejects = false := by
  cases e : run (Program.ground (n := 1) i) with
  | kept old => cases old <;> simp [e,View.remaining,View.rejects,C690.Interface.Outcome.isRejected] at found ⊢
  | certificate _ | resumed _ => simp [e,View.remaining] at found

theorem unsupported_is_typed : ∃ out, Typed (Program.ground (n := 1) unsupported) () out :=
  ⟨_,C693.GroundSchema.Plus.ExtremalControls.well_typed 0 ()⟩

theorem invariant_control (q : Residual (Program.ground (n := 1) invariant))
    (before : origin invariant = some q) (ok : C694.ArrowPilot.supported invariant = true) :
    ∃ p : Receipt (Program.ground (n := 1) invariant),
      run (Program.ground (n := 1) invariant) = .resumed p ∧
      p.before = q ∧ ∀ v out, q.Holds v out ↔ p.plan.Up v out := by
  obtain ⟨out,h⟩ := C694.RepresentativeObstruction.typed
  obtain ⟨p,_,actual⟩ := actual_resume invariant q C694.RepresentativeObstruction.inside
    (origin_readback invariant q before) ok ⟨(),out,h⟩
  exact ⟨makeReceipt invariant q p,actual,rfl,(makeReceipt invariant q p).models⟩

theorem arrow_control (q : Residual (Program.ground (n := 1) arrow))
    (before : origin arrow = some q) :
    ∃ p : Receipt (Program.ground (n := 1) arrow),
      run (Program.ground (n := 1) arrow) = .resumed p ∧
      p.before = q ∧ ∀ v out, q.Holds v out ↔ p.plan.Up v out := by
  obtain ⟨out,h⟩ := C694.FinitePreview.Controls.unsplit_typable
  obtain ⟨p,_,actual⟩ := actual_resume arrow q C694.ArrowPilot.unsplit_shape_accepted
    (origin_readback arrow q before) C694.ArrowPilot.unsplit_supported ⟨(),out,h⟩
  exact ⟨makeReceipt arrow q p,actual,rfl,(makeReceipt arrow q p).models⟩

theorem unsupported_control (r : Residual (Program.ground (n := 1) unsupported))
    (actual : origin unsupported = some r)
    (negative : (C690.Fragment.test (Program.ground (n := 1) unsupported) &&
      Yulang.I143.C687.LiteralCallReject.check unsupported) = false)
    (prepareNone : C694.ArrowPilot.prepare unsupported = none) :
    (run (Program.ground (n := 1) unsupported)).remaining = some r := by
  rw [preserved_residual_from_actual unsupported r (origin_readback unsupported r actual) negative prepareNone]
  rfl

end Yulang.I144.C695.Controls
