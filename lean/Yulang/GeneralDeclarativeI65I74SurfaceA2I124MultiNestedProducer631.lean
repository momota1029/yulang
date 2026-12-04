import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem left_leaf : RawLeafWritten file.shadow "seed" Fixtures.leftScope origin.left :=
  ⟨rfl,left_sole,rfl,left_role,rfl,rfl,
    rfl,Or.inr ⟨"既定左",rfl⟩,Or.inl ⟨"明示左",rfl⟩⟩

private theorem right_leaf : RawLeafWritten file.shadow "seed" Fixtures.rightScope origin.right :=
  ⟨rfl,right_sole,rfl,right_role,rfl,rfl,
    rfl,Or.inr ⟨"既定右",rfl⟩,Or.inr ⟨rfl,"既定右",rfl⟩⟩

private theorem left_out : RawType file.shadow Fixtures.leftRole (Fixtures.leftImpl true) "out" "rose" :=
  ⟨⟨0,some "rose",(member_lookup_iff _ _ _ _).mp (by decide),
    ⟨"one",2,rose_enum⟩,Or.inl rfl⟩,⟨"one",2,rose_enum⟩⟩

private theorem right_out : RawType file.shadow Fixtures.rightRole (Fixtures.rightImpl true) "note" "azure" :=
  ⟨⟨0,some "azure",(member_lookup_iff _ _ _ _).mp (by decide),
    ⟨"one",3,azure_enum⟩,Or.inr ⟨rfl,rfl⟩⟩,⟨"one",3,azure_enum⟩⟩

private theorem original_holder : ∃ k w ri,RawHolder file.shadow proj origin.impl k w ri ∧
    k = 0 ∧ ri = 4 := by
  let q := reserveFromHolder file.shadow proj origin.impl 0 Fixtures.leftScope 4
  have reserveOk : reserve file.shadow proj origin.impl = some q := by decide
  obtain ⟨k,w,r,hw,ho,hr⟩ := reservation_recovers_holder ((reservation_iff _ _ _ _).mp reserveOk)
  exact ⟨k,w,r,hw,ho.symm,hr.symm⟩

/-- The producer uses the written ground declarations in this file; no
complete paired result, checker acceptance or post-parse source is used. -/
theorem nested_original_ground_written :
    RawProducerWritten file.shadow proj origin := by
  refine ⟨rfl,seed_enum,pair_sole,rfl,rfl,pair_role,rfl,rfl,rfl,rfl,rfl,rfl,
    left_leaf,right_leaf,?_,rose_enum,?_⟩
  · refine ⟨"rose","azure",left_out,right_out,?_,Or.inl ⟨rfl,rfl⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
    intro v _ h
    change Rhs.named "azure" = Rhs.outVar v at h
    contradiction
  · obtain ⟨k,w,ri,h,rfl,rfl⟩ := original_holder
    exact Or.inr ⟨rfl,rfl,by decide,rfl,rfl,0,w,4,h,Or.inl ⟨rfl,rfl,rfl⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
