import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalFlow654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace C659

def sourceSite (a : ArgumentRead) (h : HeadRead) (s : Slot) : FileSite :=
  RowKeySite (positionKey a h s)

def normalizeEdge (a : ArgumentRead) (h : HeadRead) (e : Edge) : Edge :=
  ⟨e.low,e.high,e.basis,sourceSite a h e.low,sourceSite a h e.high⟩

def physicalEdges (a : ArgumentRead) (h : HeadRead) : List Edge :=
  (edges a h).map (normalizeEdge a h)

def physicalReceipt (a : ArgumentRead) (h : HeadRead) : Receipt :=
  ⟨a,h,.row,.positive,physicalEdges a h⟩

inductive WrittenPhysicalEdge (a : ArgumentRead) (h : HeadRead) : Edge → Prop where
  | lower : WrittenPhysicalEdge a h ⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩
  | copy : WrittenPhysicalEdge a h ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩
  | uncopy : WrittenPhysicalEdge a h ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩
  | bind : WrittenPhysicalEdge a h ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩
  | unbind : WrittenPhysicalEdge a h ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩
  | covariance : WrittenPhysicalEdge a h ⟨.argument,.head,.covariance,a.argumentSite,h.headerSite⟩

private theorem list_eq (a : ArgumentRead) (h : HeadRead) :
    physicalEdges a h =
  [⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩,
   ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩,
   ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩,
   ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩,
   ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩,
   ⟨.argument,.head,.covariance,a.argumentSite,h.headerSite⟩] := rfl

theorem physical_edge_exact659 (a : ArgumentRead) (h : HeadRead) (e : Edge) :
    e ∈ physicalEdges a h ↔ WrittenPhysicalEdge a h e := by
  rw [list_eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact .lower
    · exact .copy
    · exact .uncopy
    · exact .bind
    · exact .unbind
    · exact .covariance
  · intro w
    cases w
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem physical_edge_labels_match_slots659 {a : ArgumentRead} {h : HeadRead} {e : Edge}
    (w : WrittenPhysicalEdge a h e) :
    e.fromSite = sourceSite a h e.low ∧ e.intoSite = sourceSite a h e.high := by
  cases w <;> exact ⟨rfl,rfl⟩

def edgeKeys (a : ArgumentRead) (h : HeadRead) (e : Edge) : RowKey × RowKey :=
  (positionKey a h e.low,positionKey a h e.high)

theorem physical_edge_key_list659 (a : ArgumentRead) (h : HeadRead) :
    (physicalEdges a h).map (edgeKeys a h) = commonFlows a ++ headFlows a h := rfl

theorem physical_constraints_unchanged659 (a : ArgumentRead) (h : HeadRead) :
    (physicalEdges a h).map Edge.constraint = rowProblem a h := rfl

/-- The old serializer has the old behavior exactly, but does not imply
the newly requested pairing of a slot and that slot's physical window. -/
theorem legacy_covariance_target_mismatch659 (a : ArgumentRead) (h : HeadRead)
    (different : h.headerSite ≠ h.binderSite) :
    ∃ e ∈ edges a h, e.basis = .covariance ∧
      e.intoSite ≠ sourceSite a h e.high := by
  refine ⟨⟨.argument,.head,.covariance,a.argumentSite,h.binderSite⟩,?_,rfl,different.symm⟩
  unfold edges
  simp

#print axioms physical_edge_exact659
#print axioms physical_edge_labels_match_slots659
#print axioms physical_edge_key_list659
#print axioms physical_constraints_unchanged659
#print axioms legacy_covariance_target_mismatch659
end C659
