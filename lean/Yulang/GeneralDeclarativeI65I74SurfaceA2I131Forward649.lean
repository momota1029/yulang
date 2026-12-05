import Yulang.GeneralDeclarativeI65I74SurfaceA2I131UpperFrames649
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131RoleForward649

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

theorem upper_answer_alignment649 {p : PackedEntry} {d : UpperDoc} {f : Source2} {pr : ProjectionAt}
    {x : RawProducer} {c : UpperReport} {w : UpperWire} {o : OriginalReleaseRead645}
    (src : SourceWritten645 p.emit.toUTF8 p.blocks.length (.first d f pr x))
    (ans : AnswerWritten646 p.emit.toUTF8 p.blocks.length (.first d f pr x) (.upper c) (.upper w o)) :
    KnownAnswerAlignment648 p (.upper c) (.upper w o) := by
  obtain ⟨⟨bytes,lex,_,q,can,_⟩,_⟩ := src
  have frame := upper_partition_from_authored649 lex can bytes q
  obtain ⟨_,inside,z,answer,_,_,_,_,auth,_,rfl⟩ := ans
  have mem := upper_member_window649 frame lex can
  have mEq : inside.origin = d.memberSite := answer.2.1.1.1
  change AtProjectedBlock p inside.origin ∧ AtProjectedBlock p o.readUse ∧
    ∀ s ∈ [o.left.ty.site,o.left.body.site,o.right.ty.site,o.right.body.site], AtProjectedBlock p s
  refine ⟨mEq.symm ▸ mem,upper_use_window649 frame lex can auth.2.2.2.2,?_⟩
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact upper_type_window_inside649 frame auth.1
  · exact upper_body_window_inside649 frame auth.2.1
  · exact upper_type_window_inside649 frame auth.2.2.1
  · exact upper_body_window_inside649 frame auth.2.2.2.1

theorem upper_collision_alignment649 {p : PackedEntry} {d : UpperDoc} {f : Source2} {pr : ProjectionAt}
    {x : RawProducer} {k : Nat} {a b : Site}
    (src : SourceWritten645 p.emit.toUTF8 p.blocks.length (.first d f pr x))
    (ans : AnswerWritten646 p.emit.toUTF8 p.blocks.length (.first d f pr x)
      (.upperAmbiguous k a b) .noConsumerWire) :
    KnownAnswerAlignment648 p (.upperAmbiguous k a b) .noConsumerWire := by
  obtain ⟨⟨bytes,lex,_,q,can,_⟩,_⟩ := src
  have frame := upper_partition_from_authored649 lex can bytes q
  obtain ⟨_,c,v,form,_,_,rfl,rfl,_,_⟩ := ans
  exact ⟨upper_collision_field_window649 frame form lex,upper_member_window649 frame lex can⟩

/-- Exact visible-block alignment for all three authored dispatch routes.
No intermediate partition, answer or original location is supplied. -/
theorem known_answer_alignment649 (p : PackedEntry) (src : MethodSource643)
    (r : MethodReport645) (w : MethodWire646)
    (sw : SourceWritten645 p.emit.toUTF8 p.blocks.length src)
    (aw : AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w)
    (ck : checkKnown646 p.emit.toUTF8 p.blocks.length r w = true) :
    KnownAnswerAlignment648 p r w := by
  cases src <;> cases r <;> cases w <;> try contradiction
  · exact upper_answer_alignment649 sw aw
  · exact upper_collision_alignment649 sw aw
  · exact role_answer_alignment649 sw aw ck

/-- The unchanged C648 proposition, in both directions. -/
theorem scoped_known_direct_visibility_holds649 : ScopedKnownDirectVisibilityI131648 :=
  frozen_follows_from_alignment648 fun _ _ p src r w _ => known_answer_alignment649 p src r w

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
