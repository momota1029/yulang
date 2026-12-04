import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereMemberGap632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124ProjectedHolder632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632

set_option linter.unusedSimpArgs false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

private theorem written_projection :
    ProjectionWritten (authored true false).shadow projection :=
  (projection_lookup_iff _ _).mp (by decide)

private theorem ground_head :
    HeadHit (authored true false).shadow
      (.root (authored true false).shadow.producer.method) 10 :=
  ((soleHead_iff _ _ _).mpr ((selected_iff _ _ _).mp (by decide))).1

private theorem exact_projection (p : ProjectionAt)
    (h : ProjectionWritten (authored true false).shadow p) : p = projection := by
  exact Option.some.inj (((projection_lookup_iff _ _).mpr h).symm.trans
      ((projection_lookup_iff _ _).mpr written_projection))

/-- Even with no explicitly named equality on this where clause, there
is no complete raw witness on the duplicate projected member's decoded
source. Both projection phase alternatives are ruled out. -/
theorem duplicate_projected_decoded_source_has_no_raw_witness632
    (p : ProjectionAt) (x : RawProducer) (l r : Shape) :
    ¬ RawMulti (authored true false) p x l r := by
  rintro ⟨pr,gr,_,_,_,_,_,_,_,_,_,_,phase⟩
  have ep := exact_projection p pr
  subst p
  rcases phase with alt | alt
  · have e : 10 = x.root := gr.2.2.1.2 10 ground_head
    have f : 13 = x.root := alt.1
    omega
  · obtain ⟨_,_,d,k,w,ri,hd,holder,_⟩ := alt
    have atP : (authored true false).rows[projection.owner]? = some (Row2.impl (visitImpl false)) := rfl
    have dEq := Row2.impl.inj (Option.some.inj (atP.symm.trans hd))
    subst d
    have hk : k = 0 := by
      cases k with
      | zero => rfl
      | succ j =>
        have hh := holder.1
        simp [visitImpl] at hh
    subst k
    have hw := Option.some.inj (show some (child false) = some w from holder.1)
    subst w
    exact duplicate_unnamed_where_no_written_holder632 ri holder

/-- The isolated holder guard cannot select either of the duplicate
declarations. This is a holder failure, not a successful resolution
or a decision about the language-level priority on malformed input. -/
theorem unique_projection_trial_rejects_duplicate632 :
    readUniqueProjectedHolder632 (authored true false) projection (visitImpl false) 0 = none := by
  decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632
