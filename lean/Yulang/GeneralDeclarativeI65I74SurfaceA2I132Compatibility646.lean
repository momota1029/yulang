import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Proof646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- For every original file and occurrence, the repair preserves exactly
the old set of reports, including an empty result, upper ambiguity,
role no-match, and role K2. Only the role wire's provenance changes. -/
theorem preserved_reports646 (bytes : ByteArray) (q : Nat) (r : MethodReport645) :
    (∃ w, checkKnown646 bytes q r w = true) ↔
      ∃ old, checkKnown645 bytes q r old = true := by
  constructor
  · rintro ⟨w,ok⟩
    have ran : runKnown646 bytes q = some (r,w) := of_decide_eq_true ok
    obtain ⟨⟨ro,wo⟩,hold,next⟩ := Option.bind_eq_some_iff.mp ran
    cases wo with
    | upper u o =>
      have eq := (Prod.mk.inj (Option.some.inj next)).1
      exact ⟨.upper u o,by simp [checkKnown645,← eq,hold]⟩
    | noConsumerWire =>
      have eq := (Prod.mk.inj (Option.some.inj next)).1
      exact ⟨.noConsumerWire,by simp [checkKnown645,← eq,hold]⟩
    | role v =>
      simp only [Option.bind_eq_bind] at next
      obtain ⟨f,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨l,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨rr,_,next⟩ := Option.bind_eq_some_iff.mp next
      have eq := (Prod.mk.inj (Option.some.inj next)).1
      exact ⟨.role v,by simp [checkKnown645,← eq,hold]⟩
  · rintro ⟨old,ok⟩
    obtain ⟨src,hs,ha⟩ := scoped_original_reverse645 bytes q r old ok
    obtain ⟨w,_,ran⟩ := lift_known_answer646 hs ha ok
    exact ⟨w,by simp [checkKnown646,ran]⟩

/-- Any accepted role claim's four public origins are exact original
slices. This checks the authoritative public fields, not just detached
receipts on which the caller could disagree. -/
theorem checked_role_public_bytes646 {bytes : ByteArray} {q : Nat} {c : Report635}
    {b : Wire635} {l r : WrittenLeaf645}
    (ok : checkKnown646 bytes q (.role c) (.role b l r) = true) :
    OriginalTokenBytes645 bytes l.ty ∧ OriginalTokenBytes645 bytes l.body ∧
      OriginalTokenBytes645 bytes r.ty ∧ OriginalTokenBytes645 bytes r.body ∧
      b.release.left.ty.origin = ⟨l.ty.row,l.ty.site,l.ty.isDefault⟩ ∧
      b.release.left.body.origin = ⟨l.body.row,l.body.site,l.body.isDefault⟩ ∧
      b.release.right.ty.origin = ⟨r.ty.row,r.ty.site,r.ty.isDefault⟩ ∧
      b.release.right.body.origin = ⟨r.body.row,r.body.site,r.body.isDefault⟩ := by
  obtain ⟨src,_,ha⟩ := scoped_role_reverse646 bytes q (.role c) (.role b l r) ok
  cases src with
  | first _ _ _ _ => contradiction
  | second f p x a d =>
    obtain ⟨v,z,_,_,_,_,⟨lt,lb,rt,rb⟩,rfl,_⟩ := ha
    exact ⟨lt.1,lb.1,rt.1,rb.1,rfl,rfl,rfl,rfl⟩

theorem accepted_role_wire_unique646 {bytes : ByteArray} {q : Nat} {c : Report635}
    {b b' : Wire635} {l r l' r' : WrittenLeaf645}
    (h : checkKnown646 bytes q (.role c) (.role b l r) = true)
    (h' : checkKnown646 bytes q (.role c) (.role b' l' r') = true) :
    b = b' ∧ l = l' ∧ r = r' := by
  have a : runKnown646 bytes q = some (.role c,.role b l r) := of_decide_eq_true h
  have a' : runKnown646 bytes q = some (.role c,.role b' l' r') := of_decide_eq_true h'
  exact MethodWire646.role.inj (Prod.mk.inj (Option.some.inj (a.symm.trans a'))).2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
