import Yulang.I144ArrowMeetBoundaryC694
open Yulang.I144 C694
open FinitePreview.Controls
#print axioms ArrowCover.finite_arrow_union
#print axioms ArrowCover.arrow_union_factor
#print axioms ArrowCover.arrow_extrema
#print axioms ArrowCover.eval_arrow
#print axioms ArrowCover.make
#print axioms ArrowCover.discover
#print axioms ArrowPilot.actual_preview_exact
#print axioms ArrowPilot.unsplit_supported
#print axioms ArrowPilot.actual_arrow_scheme
#print axioms ArrowCover.MeetBoundary.below_meet
#print axioms ArrowCover.MeetBoundary.meet_not_below_combined
#guard !(FinitePreview.preview (n := 1) unsplitInput).isSome
#guard (ArrowPilot.preview (n := 1) unsplitInput).isSome
#guard (ArrowPilot.preview (n := 1) invariant).isSome
#guard (ArrowPilot.preview (n := 1) combined).isSome
#guard ((ArrowPilot.decideCover (table := C693.GroundSchema.schema unsplitInput.declarations)
  (C693.GroundSchema.declaration unsplit) RepresentativeObstruction.body).map
    (fun c => c.count+1)).getD 0 == 2
