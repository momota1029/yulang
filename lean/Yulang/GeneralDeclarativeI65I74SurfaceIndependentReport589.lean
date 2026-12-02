import Yulang.GeneralDeclarativeI65I74SurfaceEnumStageWireFields587

/-! Independent uniqueness, without a checker, a maker or a typed stage. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open NominalWhere579.Snapshot581.EnumRoster586 (ids_of_same_original_election_are_unique)

theorem positive_source_determines_one_role_item_and_election
    {f : File} {c : Call} {s : Election} (h : Selects f c s) :
    ∃ root role item, methodRoles f c = [(root,role)] ∧ sourceItems f c.item.value = [item] ∧
      (∀ j, ReadRootSeat f role item j) ∧ ∀ t, Selects f c t → s = t := by
  unfold Selects at h
  split at h
  next root role item hr hi =>
    refine ⟨root,role,item,hr,hi,?_,?_⟩
    · intro j member
      have each := List.all_eq_true.mp h.1 (j,Offer.unsettled) member
      simp at each
    · intro t ht
      unfold Selects at ht
      rw [hr,hi] at ht
      exact List.cons.inj (h.2.symm.trans ht.2) |>.1
  all_goals contradiction

theorem lookup_impl_agrees
    {f : File} {j i i' : Nat} {d d' : Impl}
    (h : LookupImpl f j i d) (h' : LookupImpl f j i' d') : d = d' ∧ i = i' :=
  Prod.mk.inj (Option.some.inj (h.symm.trans h'))

theorem body_origin_is_determined
    {f : File} {j : Nat} {b b' : BodyOrigin}
    (h : BodyExact f j b) (h' : BodyExact f j b') : b = b' := by
  obtain ⟨d,ld,arg,rhs⟩ := h
  obtain ⟨d',ld',arg',rhs'⟩ := h'
  obtain ⟨eq,source⟩ := lookup_impl_agrees ld ld'
  cases b
  cases b'
  cases eq
  simp_all

theorem independent_reports_are_equal
    {f : File} {c : Call} {s t : Election}
    {r r' : SelectedReport}
    (h : ExactSelectedReport f c s r.dictionary r)
    (h' : ExactSelectedReport f c t r'.dictionary r') : s = t ∧ r = r' := by
  obtain ⟨_,_,_,_,_,_,only⟩ := positive_source_determines_one_role_item_and_election h.1
  have e := only t h'.1
  subst t
  obtain ⟨_,ids,site,_,writes,root,child⟩ := h
  obtain ⟨_,ids',site',_,writes',root',child'⟩ := h'
  have deq := ids_of_same_original_election_are_unique ids ids'
  have beq := body_origin_is_determined root root'
  have ceq : r.child = r'.child := by
    cases ho : s.childOrdinal with
    | none =>
      rw [ho] at child child'
      exact child.trans child'.symm
    | some j =>
      rw [ho] at child child'
      obtain ⟨d,cl,b,ld,lc,eq,ob⟩ := child
      obtain ⟨d',cl',b',ld',lc',eq',ob'⟩ := child'
      rw [beq] at ld
      have dd := (lookup_impl_agrees ld ld').1
      subst d'
      have cc := Option.some.inj (lc.symm.trans lc')
      have bb := body_origin_is_determined ob ob'
      rw [eq,eq',cc,bb]
  refine ⟨rfl,?_⟩
  cases r
  cases r'
  simp_all

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
