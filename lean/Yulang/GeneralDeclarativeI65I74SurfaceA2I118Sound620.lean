import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Complete620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located Span)
set_option maxHeartbeats 2600000

private theorem left_site_from_read {a : Located Row} {d : Impl} {l : Where} {s : Span}
    (ha : a.value.base = .impl d) (read : a.value.whereSite a.span false = some (l,s)) :
    d.whereClause = some l ∧ spanAt a.span (implLead d) (whereText l) = s := by
  cases caseL : d.whereClause with
  | none => simp [Row.whereSite,ha,caseL] at read
  | some v =>
    simp [Row.whereSite,ha,caseL,Prod.mk.injEq] at read
    rcases read with ⟨rfl,hl⟩
    exact ⟨rfl,hl⟩

private theorem right_site_from_read {a : Located Row} {d : Impl} {l r : Where} {s : Span}
    (ha : a.value.base = .impl d) (left : d.whereClause = some l)
    (read : a.value.whereSite a.span true = some (r,s)) :
    a.value.second = some r ∧ spanAt a.span (implLead d ++ WhereBefore l) (whereText r) = s := by
  cases caseR : a.value.second with
  | none => simp [Row.whereSite,ha,caseR] at read
  | some v =>
    simp [Row.whereSite,ha,caseR,Prod.mk.injEq,implWherePrefix,left] at read
    rcases read with ⟨rfl,hr⟩
    exact ⟨rfl,hr⟩

theorem recomputed_file_acceptance_has_independent_original_evidence :
    RecomputedPhysicalSoundI118 := by
  intro b f q rpt w canon run
  unfold evaluateFile at run
  by_cases hground : noRec f = true
  · simp only [hground,Bool.not_true,Bool.false_eq_true,ite_false] at run
    obtain ⟨anchor,atA,run⟩ := Option.bind_eq_some_iff.mp run
    cases callTag : anchor.value.base <;> rw [callTag] at run <;> try contradiction
    rename_i c
    cases vtag : c.operand <;> simp only [vtag] at run <;> try contradiction
    rename_i item tag
    obtain ⟨e,readEnum,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨origin,atE,run⟩ := Option.bind_eq_some_iff.mp run
    by_cases etag : origin.value.base = .enum item tag
    · simp only [etag,bne_self_eq_false,Bool.false_eq_true,ite_false] at run
      obtain ⟨i,hitR,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨a,d⟩,atR,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨l,siteL⟩,whereL,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨r,siteR⟩,whereR,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨li,hitL,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨ri,hitRR,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨lb,lv,le⟩,lget,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨rb,rv,re⟩,rget,run⟩ := Option.bind_eq_some_iff.mp run
      let xs := captured l lv ++ captured r rv
      by_cases eLeft : readValue xs l.expected = some lv
      · by_cases eRight : readValue xs r.expected = some rv
        · simp only [show readValue (captured l lv ++ captured r rv) l.expected = some lv from eLeft,
            show readValue (captured l lv ++ captured r rv) r.expected = some rv from eRight,
            bne_self_eq_false,Bool.or_self,Bool.false_eq_true,ite_false] at run
          obtain ⟨o,out,run⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨ov,oread,run⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨oe,oeRead,run⟩ := Option.bind_eq_some_iff.mp run
          let ws := [whereWrite f.rows.length i false siteL le,whereWrite f.rows.length i true siteR re,
            rootWrite f.rows.length i (a.value.ordinalOutputSpan a.span d o) oe]
          let st := stateAfter q e ws
          by_cases checked : fitCheck q e ws st = true
          · dsimp [ws,st] at checked
            simp only [checked,Bool.not_true,Bool.false_eq_true,ite_false,
              Option.pure_def] at run
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
            have rootAt := read_impl_iff_written_impl.mp atR
            obtain ⟨first,siteL_eq⟩ := left_site_from_read rootAt.2 whereL
            obtain ⟨second,siteR_eq⟩ := right_site_from_read rootAt.2 first whereR
            obtain ⟨al,dl,lo,atL,l0,l02,lout,lname,lrhs,leAt,lbEq⟩ :=
              read_child_writes_only_independent_ground_value lget
            obtain ⟨ar,dr,ro,atRR,r0,r02,rout,rname,rrhs,reAt,rbEq⟩ :=
              read_child_writes_only_independent_ground_value rget
            let env (n : String) := (xs.find? (fun x => x.1 == n)).map Prod.snd
            let s : Selection := ⟨i,li,ri,le,re,oe⟩
            have src : PositiveAt f c item s :=
              ⟨⟨a,al,ar,d,dl,dr,l,r,lo,ro,o,env,lv,rv,ov,rootAt,atL,atRR,first,second,l0,l02,r0,r02,
                lout,rout,out,lname,rname,executable_winner_iff_source_winner.mp hitR,
                executable_winner_iff_source_winner.mp hitL,executable_winner_iff_source_winner.mp hitRR,
                lrhs,rrhs,⟨(read_value_is_source_value ..).mp eLeft,(read_value_is_source_value ..).mp eRight⟩,
                (read_value_is_source_value ..).mp oread,leAt,reAt,namedAt_reads_an_authored_enum oeRead⟩⟩
            have actual : ActualGroundCall f q c e :=
              ⟨projected_statement_is_a_literal_row_read.mpr ⟨anchor,atA,callTag⟩,
                item,tag,vtag,projected_statement_is_a_literal_row_read.mpr ⟨origin,atE,etag⟩⟩
            refine ⟨c,e,item,tag,s,Examples.noRec_iff_ground.mp hground,actual,vtag,src,anchor,origin,a,
              al,ar,d,dl,dr,l,r,o,atA,atE,rootAt,atL,atRR,first,second,out,?_,rfl,rfl,rfl,rfl,rfl,
              ordered_original_tape_is_exact ..,ordered_original_tape_is_exact ..,ordered_original_tape_is_exact ..,
              ?_,rfl,fit_check_iff.mp checked⟩
            · rw [lbEq,rbEq,(parent_two_clauses_and_spans_are_read_from_their_root rootAt first second).2.2.2]
            · rw [siteL_eq,siteR_eq,←authored_parent_output_span_is_the_post_write_rhs first second o]
          · simp [ws,st,checked] at run
        · simp [xs,eRight] at run
      · simp [xs,eLeft] at run
    · simp [etag] at run
  · simp [hground] at run

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
