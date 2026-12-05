import ProducerLocality658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- This view deliberately has no recursive-consumer field. It includes
the completed earlier solve and every retained physical witness. -/
structure LocatedProducerFootprint where
  producer : ProducerFootprint
  windows : ReleaseTokens654
  anchors : ProducerAnchors655
  projection : ProjectionWindow655

def ProducerEvidence.locatedFootprint (e : ProducerEvidence) : LocatedProducerFootprint :=
  ⟨ProducerFootprint.ofProducer e.producer,e.windows,e.anchors,e.projection⟩

def locateProducer (files : List OriginalFile) (q : OriginalOccurrence) (p : UpperProducer655) :
    Option LocatedProducerFootprint := do
  let w ← readUpperReleaseTokens655 files p
  let a ← readProducerAnchors655 files q p
  let j ← readProjectionWindow655 files p
  return ⟨ProducerFootprint.ofProducer p,w,a,j⟩

theorem located_producer_ignores_terminal658 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List KeptDecl) (s : WrittenReleaseStub) (a : ProjectionAt) (g : GroundRelease)
    (t u : UpperTerminal655) :
    locateProducer files q ⟨ds,producerView655 t s ds,a,g⟩ =
      locateProducer files q ⟨ds,producerView655 u s ds,a,g⟩ := rfl

/-- Location reads are ordinal-independent after the producer is given;
this says nothing about whether that producer may be submitted at an
arbitrary occurrence. The top-level reader still authenticates it. -/
theorem locate_producer_needs_the_path_not_another_consumer_ordinal658
    (files : List OriginalFile) (q u : OriginalOccurrence) (p : UpperProducer655)
    (paths : q.path = u.path) :
    locateProducer files q p = locateProducer files u p := by
  simp [locateProducer,readProducerAnchors655,paths]

theorem readEvidence_forget_placeholder658 (files : List OriginalFile) (q : OriginalOccurrence) :
    (readEvidence files q).map ProducerEvidence.locatedFootprint =
      (producerAt files q).bind (locateProducer files q) := by
  cases p : producerAt files q with
  | none => simp [readEvidence,p]
  | some a =>
    cases w : readUpperReleaseTokens655 files a with
    | none => simp [readEvidence,locateProducer,p,w]
    | some b =>
      cases r : readProducerAnchors655 files q a with
      | none => simp [readEvidence,locateProducer,p,w,r]
      | some c =>
        cases j : readProjectionWindow655 files a with
        | none => simp [readEvidence,locateProducer,p,w,r,j]
        | some d => simp [readEvidence,locateProducer,p,w,r,j,ProducerEvidence.locatedFootprint]

#print axioms located_producer_ignores_terminal658
#print axioms locate_producer_needs_the_path_not_another_consumer_ordinal658
#print axioms readEvidence_forget_placeholder658
end C658
