import FallbackObserved

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Fallback

def inspectingHead : HeadRead := {rowHead with head := {rowHead.head with
  first := .record "w" (.nominal "T")}}
def childWhere : WhereAt := ⟨⟨"Q",[.var "a"],none⟩,⟨"abstract-only",0,0,1⟩⟩

/-- Ordinary payload observations cannot be erased when a constructor
is inspected: changing the local shape to a cyclic shape changes
selection to K2. This is an abstract shape contrast, not a claim of
source admission for a function payload. -/
theorem inspection_cannot_be_erased657 :
    whereElection (.record "w" (.nominal "T")) [(inspectingHead,[])] = .kept inspectingHead ∧
      whereElection (.record "w" (.cycle 0)) [(inspectingHead,[])] = .rejectedK2 := by
  decide

/-- The same non-inspecting head becomes payload-dependent if a where
argument demands the captured value. This is why the current literal
fallback fragment does not silently strip where clauses. -/
theorem captured_where_cannot_be_erased657 :
    whereElection (.record "w" (.nominal "T")) [(rowHead,[childWhere])] = .kept rowHead ∧
      whereElection (.record "w" (.cycle 0)) [(rowHead,[childWhere])] = .rejectedK2 := by
  decide

#print axioms inspection_cannot_be_erased657
#print axioms captured_where_cannot_be_erased657
end C657Fallback
