import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureCore620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def forgedWire : Wire2 := {wire with leftTape := [⟨7,0,true⟩,⟨8,1,true⟩]}
def droppedWire : Wire2 := {wire with leftTape := [⟨8,1,true⟩]}
def reorderedWire : Wire2 := {wire with leftTape := wire.leftTape.reverse}
def wrongSite : Wire2 := {wire with writes := writes.map (fun w =>
  if w.site = .second then {w with span := ⟨526,555⟩} else w)}
def wrongDest : Wire2 := {wire with writes := writes.map (fun w =>
  if w.site = .second then {w with slot := 69} else w)}
def wrongState : Wire2 := {wire with post := wire.post.reverse}

/-- Separate the finite physical mutation proofs from the general
decoder completeness obligation. -/
theorem physical_mutations_are_rejected_after_the_actual_decode
    {b : ByteArray} (d : decode b = some f) :
    checkOriginal b 11 report wire = true ∧
    checkOriginal b 11 report forgedWire = false ∧
    checkOriginal b 11 report droppedWire = false ∧
    checkOriginal b 11 report reorderedWire = false ∧
    checkOriginal b 11 report wrongSite = false ∧
    checkOriginal b 11 report wrongDest = false ∧
    checkOriginal b 11 report wrongState = false := by
  have eval : evaluate b 11 = some (report,wire) := by
    rw [evaluate,d]
    exact positive_physical_evaluation_of_decoded_original
  have forged : wire ≠ forgedWire := fun h =>
    (show wire.leftTape ≠ forgedWire.leftTape by decide) (congrArg Wire2.leftTape h)
  have dropped : wire ≠ droppedWire := fun h =>
    (show wire.leftTape ≠ droppedWire.leftTape by decide) (congrArg Wire2.leftTape h)
  have reordered : wire ≠ reorderedWire := fun h =>
    (show wire.leftTape ≠ reorderedWire.leftTape by decide) (congrArg Wire2.leftTape h)
  have site : wire ≠ wrongSite := fun h =>
    (show wire.writes ≠ wrongSite.writes by decide) (congrArg Wire2.writes h)
  have dest : wire ≠ wrongDest := fun h =>
    (show wire.writes ≠ wrongDest.writes by decide) (congrArg Wire2.writes h)
  have state : wire ≠ wrongState := fun h =>
    (show wire.post ≠ wrongState.post by decide) (congrArg Wire2.post h)
  simp [checkOriginal,eval,forged,dropped,reordered,site,dest,state]

theorem both_canonical_negatives_have_no_byte_only_claim_after_decode
    {amb mismatch : ByteArray} (da : decode amb = some multiple) (dm : decode mismatch = some late)
    (r : Report2) (w : Wire2) :
    checkOriginal amb 12 r w = false ∧ checkOriginal mismatch 11 r w = false := by
  simp [checkOriginal,evaluate,da,dm,true_overlap_and_late_mismatch_run_to_no_positive_outcome.1,
    true_overlap_and_late_mismatch_run_to_no_positive_outcome.2]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
