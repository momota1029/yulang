import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootSelection585

/-! Construct the selected body's original receipt from the same ordinal
that the solved route returned. Capturing the payload adds no child and
no writes. The receipt is not a body evaluator or a full surface checker. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583

def positiveReportAt (p : TypedPrefix) (st : Stage) (j : Nat) : Option SelectedReport := do
  let row ← st.registry[j]?
  if row.whereClause.isSome then none else
    return ⟨p.call.callSpan,.node (key row.source) [],⟨row.source,j,row.rhs⟩,none,[]⟩

theorem positive_route_has_actually_selected_the_located_body
    {f : File} {q root j : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {out : Routing}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (run : routeWrittenSolvedRoot t = some out) (pos : out.outcome = .uniqueWhereFree j) :
    ∃ st rep, Lower578.lower t = some st ∧ positiveReportAt p st j = some rep ∧
      ExactSelectedReport f c ⟨j,none⟩ rep.dictionary rep := by
  obtain ⟨a,s,st,_,o,h,_,stLow,es,_,_,_,_,orig,fits⟩ :=
    actual_written_root_routes_exactly sc ca em rt raw
  have e := Option.some.inj (h.symm.trans run)
  subst o
  have select := actual_positive_route_implies_independent_source_selection sc ca em rt raw run pos
  rw [pos] at fits
  have jIn : j ∈ out.rows.filterMap ready := fits.2.1.symm ▸ List.mem_cons_self
  obtain ⟨x,atX,this⟩ := List.mem_filterMap.mp jIn
  have own := orig x atX
  cases x with
  | mk ord src role recv pt mark =>
    cases mark <;> try contradiction
    case captureReady =>
      have same : ord = j := Option.some.inj this
      subst ord
      obtain ⟨row,d,atRow,loc,atSource,_,_,_,_,_,_,wc,_⟩ := own
      obtain ⟨d',loc',_,body,wc'⟩ := es.exactRegistry j row atRow
      have sameD : d' = d := by
        rw [atSource] at loc'
        exact (Prod.mk.inj (Option.some.inj (loc'.symm.trans loc))).1
      subst d'
      have noneClause : row.whereClause = none := wc'.trans wc
      let rep : SelectedReport :=
        ⟨p.call.callSpan,.node (key row.source) [],⟨row.source,j,row.rhs⟩,none,[]⟩
      have locEq : LookupImpl f j row.source d := atSource.symm ▸ loc
      refine ⟨st,rep,stLow,?_,select,?_,raw.prefixExact.exactOccurrence.callSpan,rfl,rfl,
        ⟨d,locEq,rfl,body⟩,rfl⟩
      · simp [rep,positiveReportAt,atRow,noneClause]
      · exact ⟨row.source,d,locEq,rfl⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
