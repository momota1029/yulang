import FallbackExtension657
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- Independently sourced producer of a row-marked occurrence. The
caller supplies the files and occurrence, never an already decoded
recursive call or a candidate/solver packet. -/
def producerAt (files : List OriginalFile) (q : OriginalOccurrence) : Option UpperProducer655 := do
  let f ← readFrontier655 files q
  let st ← readUpperStatic655 files f.entry q
  let row ← readBoundRow655 f.entry st.terminal
  readUpperProducer655 f.entry st.terminal row

def AuthoredProducerAt (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) : Prop :=
  ∃ f st row, FrontierWritten655 files q f ∧
    UpperStaticWritten655 files f.entry q st ∧
    BoundRowWritten655 f.entry st.terminal row ∧ UpperProducerWritten655 f.entry st.terminal row p

theorem producer_at_exact658 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) : producerAt files q = some p ↔ AuthoredProducerAt files q p := by
  constructor
  · intro h
    unfold producerAt at h
    obtain ⟨f,fr,a⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,sr,b⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨row,rr,c⟩ := Option.bind_eq_some_iff.mp b
    exact ⟨f,st,row,(frontier_exact655 _ _ _).mp fr,(upper_static_exact655 _ _ _ _).mp sr,
      (bound_row_exact655 _ _ _).mp rr,(upper_producer_exact655 _ _ _ _).mp c⟩
  · rintro ⟨f,st,row,fw,sw,rw,pw⟩
    have fr := (frontier_exact655 _ _ _).mpr fw
    have sr := (upper_static_exact655 _ _ _ _).mpr sw
    have rr := (bound_row_exact655 _ _ _).mpr rw
    have pr := (upper_producer_exact655 _ _ _ _).mpr pw
    simp [producerAt,fr,sr,rr,pr]

theorem producer_at_has_origin658 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (h : AuthoredProducerAt files q p) : UpperOrigin655 files q p := by
  obtain ⟨f,st,row,fw,_,_,pw⟩ := h
  exact ⟨f.entry,st.terminal,row,fw.1,pw⟩

structure ProducerEvidence where
  producer : UpperProducer655
  windows : ReleaseTokens654
  anchors : ProducerAnchors655
  projection : ProjectionWindow655
  deriving DecidableEq, Repr

def readEvidence (files : List OriginalFile) (q : OriginalOccurrence) : Option ProducerEvidence := do
  let p ← producerAt files q
  let ws ← readUpperReleaseTokens655 files p
  let a ← readProducerAnchors655 files q p
  let j ← readProjectionWindow655 files p
  return ⟨p,ws,a,j⟩

def EvidenceWritten (files : List OriginalFile) (q : OriginalOccurrence) (e : ProducerEvidence) : Prop :=
  AuthoredProducerAt files q e.producer ∧
  UpperReleaseTokensWritten655 files e.producer e.windows ∧
  ProducerAnchorsWritten655 files q e.producer e.anchors ∧
  ProjectionWindowWritten655 files e.producer e.projection

theorem evidence_exact658 (files : List OriginalFile) (q : OriginalOccurrence) (e : ProducerEvidence) :
    readEvidence files q = some e ↔ EvidenceWritten files q e := by
  constructor
  · intro h
    unfold readEvidence at h
    obtain ⟨p,pr,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws,wr,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨a,ar,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨j,jr,r⟩ := Option.bind_eq_some_iff.mp r
    cases Option.some.inj r
    exact ⟨(producer_at_exact658 _ _ _).mp pr,(upper_release_tokens_exact655 _ _ _).mp wr,
      producer_anchors_read_exact655.mp ar,(projection_window_exact655 _ _ _).mp jr⟩
  · rintro ⟨pr,wr,ar,jr⟩
    have p := (producer_at_exact658 _ _ _).mpr pr
    have w := (upper_release_tokens_exact655 _ _ _).mpr wr
    have a := producer_anchors_read_exact655.mpr ar
    have j := (projection_window_exact655 _ _ _).mpr jr
    cases e
    simp [readEvidence,p,w,a,j]

/-- No extra search or hypothesis about retained windows is needed once
the producer at the genuine source occurrence is established. -/
theorem evidence_total_on_authored_producer658 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (h : AuthoredProducerAt files q p) :
    ∃ e : ProducerEvidence, e.producer = p ∧ EvidenceWritten files q e ∧
      readEvidence files q = some e := by
  have origin := producer_at_has_origin658 h
  obtain ⟨ws,_,w⟩ := upper_release_tokens_total655 origin
  obtain ⟨a,ra,_,_⟩ := original_producer_anchors_total655 origin
  obtain ⟨j,_,rw⟩ := original_upper_projection_window_total655 origin
  let e : ProducerEvidence := ⟨p,ws,a,j⟩
  have sound : EvidenceWritten files q e := ⟨h,w,producer_anchors_read_exact655.mp ra,rw⟩
  exact ⟨e,rfl,sound,(evidence_exact658 _ _ _).mpr sound⟩

#print axioms producer_at_exact658
#print axioms evidence_exact658
#print axioms evidence_total_on_authored_producer658
end C658
