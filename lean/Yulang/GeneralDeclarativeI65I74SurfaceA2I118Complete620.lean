import Yulang.GeneralDeclarativeI65I74SurfaceA2I118IngressFacts620
import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureSource620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located Span)
set_option maxHeartbeats 1400000

private theorem parent_output_read_has_an_actual_sibling_binder {b : ByteArray} {f : File2}
    {i : Nat} {a : Located Row} {d : Impl} {l r : Where} {o : Output}
    (scope : Canonical b f) (rd : WrittenImplAt f i a d) (lo : d.whereClause = some l)
    (ro : a.value.second = some r) (out : d.output = some o) :
    ∀ v, o.rhs = .outVar v → l.expected = .outVar v ∨ r.expected = .outVar v := by
  intro v hv
  have ok := scope.2.2
  unfold grammar2 at ok
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (a,i) (List.mem_zipIdx_iff_getElem?.mpr rd.1)
  simp only [rd.2,syntaxImpl,Bool.and_eq_true,out,hv] at test
  simpa [Row.clauses,rd.2,lo,ro] using test.2.2

theorem recomputed_file_accepts_every_independent_positive_selection :
    RecomputedPhysicalCompleteI118 := by
  intro b f q c e item tag selection canon ground call variant pos
  obtain ⟨anchor,origin,atA,shapeA,enumRead,atE,shapeE⟩ :=
    ground_actual_call_restores_both_byte_located_anchors canon call variant
  obtain ⟨a,al,ar,root,left,right,l,r,lo,ro,o,env,lv,rv,v,rootAt,leftAt,rightAt,
    first,second,leftNone,leftNo2,rightNone,rightNo2,leftOut,rightOut,rootOut,leftName,rightName,
    rootWin,leftWin,rightWin,leftValue,rightValue,meaning,parentValue,lvAt,rvAt,vAt⟩ := pos.evidence
  obtain ⟨rootImpl,leftSite,rightSite,rootBody⟩ :=
    parent_two_clauses_and_spans_are_read_from_their_root rootAt first second
  let L := spanAt a.span (implLead root) (whereText l)
  let R := spanAt a.span (implLead root ++ WhereBefore l) (whereText r)
  let O := spanAt a.span (implLead root ++ WhereBefore l ++ WhereBefore r ++ "type " ++ o.name ++ " = ") o.rhs.spell
  let lb := OriginBodies al left ""
  let rb := OriginBodies ar right ""
  let ws := [whereWrite f.rows.length selection.root false L selection.vLeft,
    whereWrite f.rows.length selection.root true R selection.vRight,rootWrite f.rows.length selection.root O selection.vRoot]
  let st := stateAfter q e ws
  let cs := c.span anchor.span
  let rpt : Report2 := ⟨cs,OriginBodies a root (WhereBefore l ++ WhereBefore r),lb,rb,dictionary selection⟩
  let w : Wire2 := ⟨[.root q cs,.namedItem q e origin.span],[0,1],[],[],tape f (.root c.method),
    tape f (.child l.role item),tape f (.child r.role item),ws,st,[]⟩
  have qlt : q < f.rows.length := (List.getElem?_eq_some_iff.mp atA).choose
  have ilt : selection.root < f.rows.length := (List.getElem?_eq_some_iff.mp rootAt.1).choose
  have fits : Fits q e ws st :=
    assigned_ground_state_really_fits_the_three_physical_writes qlt ilt L R O _ _ _
  have lread : readChildren f selection.left l.outName = some (lb,lv,selection.vLeft) :=
    each_independent_ground_child_write_is_read_back canon
      ⟨al,left,lo,leftAt,leftNone,leftNo2,leftOut,leftName,leftValue,lvAt,rfl⟩
  have rread : readChildren f selection.right r.outName = some (rb,rv,selection.vRight) :=
    each_independent_ground_child_write_is_read_back canon
      ⟨ar,right,ro,rightAt,rightNone,rightNo2,rightOut,rightName,rightValue,rvAt,rfl⟩
  have vo := parent_output_read_has_an_actual_sibling_binder canon rootAt first second rootOut
  obtain ⟨lvOK,rvOK,vOK⟩ :=
    selecting_both_sibling_outputs_realizes_the_common_environment meaning parentValue vo
  refine ⟨rpt,w,?_,?_⟩
  · refine ⟨pos,anchor,origin,a,al,ar,root,left,right,l,r,o,atA,atE,rootAt,leftAt,rightAt,
      first,second,rootOut,rfl,rfl,rfl,rfl,rfl,rfl,ordered_original_tape_is_exact ..,
      ordered_original_tape_is_exact ..,ordered_original_tape_is_exact ..,rfl,rfl,fits⟩
  · have noRec := Examples.noRec_iff_ground.mpr ground
    have hitRoot := executable_winner_iff_source_winner.mpr rootWin
    have hitLeft := executable_winner_iff_source_winner.mpr leftWin
    have hitRight := executable_winner_iff_source_winner.mpr rightWin
    have takeV := canonical_enum_lookup_is_complete canon vAt
    have fit := fit_check_iff.mpr fits
    simp [evaluateFile,noRec,atA,shapeA,variant,enumRead,atE,shapeE,hitRoot,rootImpl,leftSite,rightSite,
      hitLeft,hitRight,lread,rread,lvOK,rvOK,rootOut,vOK,takeV,
      authored_parent_output_span_is_the_post_write_rhs first second o,rootBody,rpt,w,L,R,O,lb,rb,ws,st,
      fit,cs]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
