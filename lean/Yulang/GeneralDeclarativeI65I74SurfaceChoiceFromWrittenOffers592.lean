import Yulang.GeneralDeclarativeI65I74SurfaceTypedLexicalEntry592

/-! The source choice forces a particular original offered row. The
written child case cannot use a recursive operand as a nominal leaf. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

theorem positive_election_uses_the_actual_named_root_offer
    {f : File} {c : Call} {s : Election} {i : Nat} {item : Nat ⊕ Nat} {name : String}
    {d : Impl} {src : Nat} (pick : Selects f c s) (role : RootRole f c i name)
    (its : sourceItems f c.item.value = [item])
    (lookup : LookupImpl f s.rootOrdinal src d) :
    d.roleName = name ∧ sourceOffer f item d = .applicable s.childOrdinal := by
  unfold Selects at pick
  rw [role,its] at pick
  change (rootOffers f name item).all _ = true ∧ _ = [s] at pick
  have chosen := pick.2
  have mem : s ∈ (rootOffers f name item).filterMap (fun (j,a) => match a with
    | .applicable child => some (⟨j,child⟩ : Election)
    | _ => none) := chosen.symm ▸ List.mem_cons_self
  obtain ⟨⟨j,o⟩,entry,sh⟩ := List.mem_filterMap.mp mem
  cases o with
  | mismatch => contradiction
  | unsettled => contradiction
  | applicable ch =>
    have eq := Option.some.inj sh
    have hj : j = s.rootOrdinal := congrArg Election.rootOrdinal eq
    have hc : ch = s.childOrdinal := congrArg Election.childOrdinal eq
    subst j
    subst ch
    unfold rootOffers at entry
    obtain ⟨⟨⟨decl,owner⟩,k⟩,row,yes⟩ := List.mem_filterMap.mp entry
    by_cases nm : decl.roleName = name
    · simp only [ite_eq_left nm,Option.some.injEq,Prod.mk.injEq] at yes
      obtain ⟨ord,off⟩ := yes
      subst k
      have haveRow := List.mem_zipIdx_iff_getElem?.mp row
      have e := Prod.mk.inj (Option.some.inj (haveRow.symm.trans lookup))
      rw [e.1] at nm off
      exact ⟨nm,off⟩
    · simp [nm] at yes

theorem a_selected_source_offer_has_a_list_head {f : File} {d : Impl} {a : Nat ⊕ Nat}
    {chosen : Option Nat} (h : sourceOffer f a d = .applicable chosen) :
    ∃ binder, d.head = .list binder := by
  cases e : d.head with
  | named n => simp [sourceOffer,e] at h
  | list binder => exact ⟨binder,rfl⟩

theorem a_recursive_item_offer_cannot_have_a_selected_child
    {f : File} {d : Impl} {i : Nat} {ch : Option Nat}
    (h : sourceOffer f (.inr i) d = .applicable ch) :
    d.prereq = none ∧ ch = none := by
  obtain ⟨v,head⟩ := a_selected_source_offer_has_a_list_head h
  cases forD : d.prereq with
  | none =>
    have eq := Offer.applicable.inj (show Offer.applicable none = .applicable ch from by
      simpa only [sourceOffer,head,forD] using h)
    exact ⟨rfl,eq.symm⟩
  | some cl => simp [sourceOffer,head,forD] at h

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
