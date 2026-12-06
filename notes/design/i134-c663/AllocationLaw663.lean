import AuthoredPair663
import OriginView662

open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570 (labelKey returned)

namespace AuthoredPair663

/-- The original-source prelude determines the allocation number via
the retained declaration count, not via semantic record equality. -/
theorem authored_graph_index663 {fs : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (h : PreludeOriginWritten fs q p) :
    p.graph.actualItem = 4 * p.lexical.length ∧
      p.graph.field = labelKey p.source.recursion.field := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,source,_,_,_,_,_,_,_,graph⟩ := h
  change _ ∧ _ ∧ I121.ExactGraph _ _ at graph
  have i := graph.2.2.2.2.2.1
  have lab := graph.2.2.2.2.2.2.2.1
  have length : p.source.decls.length = p.lexical.length := by simp [source]
  have loc : (recView p.source).recRow = p.source.decls.length := by
    simp [recView,I121.Document.recRow]
  constructor
  · change p.graph.actualItem = returned (recView p.source).recRow at i
    rw [i,loc,length,returned]
  · simpa [recView] using lab

theorem one_retained_decl_rebases_by_four663
    {fs gs : List OriginalFile} {q r : OriginalOccurrence} {p h : PreludePacket}
    (hp : PreludeOriginWritten fs q p) (hh : PreludeOriginWritten gs r h)
    (oneMore : h.lexical.length = p.lexical.length + 1) :
    h.graph.actualItem = p.graph.actualItem + 4 := by
  have a := (authored_graph_index663 hp).1
  have b := (authored_graph_index663 hh).1
  omega

/-- When one declaration is added to independently attested preludes
without changing the recursion field, neither concrete occurrence
number can be borrowed, although both recover the same regular value. -/
theorem one_retained_decl_cannot_be_transport_authority663
    {fs gs : List OriginalFile} {q r : OriginalOccurrence} {p h : PreludePacket}
    (hp : PreludeOriginWritten fs q p) (hh : PreludeOriginWritten gs r h)
    (oneMore : h.lexical.length = p.lexical.length + 1)
    (field : p.source.recursion.field = h.source.recursion.field) (label : String) :
    let expected := regularRecord label p.graph
    h.graph.actualItem = p.graph.actualItem + 4 ∧
      sourceRecordView p.graph (.record label (.cycle p.graph.actualItem)) = some expected ∧
      sourceRecordView h.graph (.record label (.cycle h.graph.actualItem)) = some expected ∧
      sourceRecordView p.graph (.record label (.cycle h.graph.actualItem)) = none ∧
      sourceRecordView h.graph (.record label (.cycle p.graph.actualItem)) = none := by
  have i := one_retained_decl_rebases_by_four663 hp hh oneMore
  have a := (authored_graph_index663 hp).2
  have b := (authored_graph_index663 hh).2
  have f : p.graph.field = h.graph.field := by rw [a,b,field]
  have ne : p.graph.actualItem ≠ h.graph.actualItem := by omega
  exact ⟨i, C662OriginStudy.authored_preludes_do_not_exchange_occurrence_number label hp hh f ne⟩

#print axioms authored_graph_index663
#print axioms one_retained_decl_rebases_by_four663
#print axioms one_retained_decl_cannot_be_transport_authority663

end AuthoredPair663
