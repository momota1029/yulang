import Yulang.GeneralDeclarativeI65I74SurfaceA2I131RoleFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

/-- A nonempty subspan of an already aligned window has the same
authored block, independent of the quotient or caller's selected impl. -/
theorem subspan_in_same_block648 {p : PackedEntry} {span inner : Site}
    (outer : AtProjectedBlock p span) (lo : span.lo ≤ inner.lo)
    (positive : inner.lo < inner.hi) (hi : inner.hi ≤ span.hi) :
    AtProjectedBlock p inner := by
  obtain ⟨before,after,b,lb,hb,eq,ord,cap,rfl⟩ := outer
  let base := packBytePrefix648 before
  refine ⟨before,after,b,inner.lo-base,inner.hi-base,eq,?_,?_,?_⟩
  · change base+lb ≤ inner.lo at lo
    omega
  · change inner.hi ≤ base+hb at hi
    omega
  · rcases inner with ⟨x,y⟩
    change base+lb ≤ x at lo
    change y ≤ base+hb at hi
    change x < y at positive
    change (⟨x,y⟩ : Site) = ⟨base+(x-base),base+(y-base)⟩
    simp only [Site.mk.injEq]
    omega

/-- The lexical recursive binding lies inside whichever of the two
ordinary operands actually contains it; reading it does not invent a
third operand or reuse a producer-local span. -/
theorem written_use_subspan648 {f : Source2} {i : Nat} {s : Site}
    (bound : 0 < f.producer.binding.utf8ByteSize)
    (h : writtenUse f i = some s) :
    (f.argSite i).lo ≤ s.lo ∧ s.lo < s.hi ∧ s.hi ≤ (f.argSite i).hi := by
  have hArg : (f.argSite i).hi = (f.argSite i).lo + (f.consumer.argument i).emit.utf8ByteSize := rfl
  unfold writtenUse at h
  cases ha : f.consumer.argument i with
  | atom n tag => simp [ha] at h
  | direct c n =>
    simp only [ha,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · contradiction
    next ok =>
      cases Option.some.inj h
      simp only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] at ok
      rw [← ok.2] at bound
      simp only [ha,WrittenArg.emit] at hArg
      simp only [I122.slice,String.empty_append,String.utf8ByteSize_append] at hArg ⊢
      omega
  | listed c n =>
    simp only [ha,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · contradiction
    next ok =>
      cases Option.some.inj h
      simp only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] at ok
      rw [← ok.2] at bound
      simp only [ha,WrittenArg.emit] at hArg
      simp only [I122.slice,String.utf8ByteSize_append] at hArg ⊢
      omega
  | record l c n =>
    simp only [ha,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · contradiction
    next ok =>
      cases Option.some.inj h
      simp only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] at ok
      rw [← ok.2] at bound
      simp only [ha,WrittenArg.emit] at hArg
      simp only [I122.slice,String.utf8ByteSize_append] at hArg ⊢
      omega

/-- The accepted released binding is one of the original written
ordinary arguments, rather than merely having the same spelling. -/
theorem run635_written_binding_site648 {f : Source2} {q : Nat} {c : Report635} {w : Wire635}
    (h : run635 f q = some (c,w)) :
    ∃ i, (i = 0 ∨ i = 1) ∧ writtenUse f i = some w.argumentRead.grant.useSite := by
  unfold run635 at h
  split at h
  · contradiction
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  have mem : u ∈ ([0,1].filterMap (writtenUse f)) := by
    unfold unique at hu
    split at hu <;> simp_all
  obtain ⟨i,ii,atUse⟩ := List.mem_filterMap.mp mem
  have atIndex : i = 0 ∨ i = 1 := by simpa using ii
  split at h
  · contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨i,atIndex,atUse⟩

theorem role_binding_aligned_after_partition648 {p : PackedEntry} {f : Source2}
    {q : Nat} {c : Report635} {w : Wire635}
    (frame : RolePartition648 p f) (nm : 0 < f.producer.binding.utf8ByteSize)
    (h : run635 f q = some (c,w)) :
    AtProjectedBlock p w.argumentRead.grant.useSite := by
  obtain ⟨i,in_,use_⟩ := run635_written_binding_site648 h
  obtain ⟨lo,pos,hi⟩ := written_use_subspan648 nm use_
  exact subspan_in_same_block648 (role_ports_after_partition648 p f frame i in_) lo pos hi

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
