import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereGuards632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false

private theorem named_label_matches (w : Where2) (n : String) :
    w.named.elim true (fun x => x.1 == n) = true ↔
      w.named = none ∨ ∃ e,w.named = some (n,e) := by
  cases w.named with
  | none => simp
  | some x => obtain ⟨label,term⟩ := x; simp

/-- Isolate one written position of the projected where holder. It
requires a unique declaration of the named associated member, not
merely a label in the target role. The frozen reader is not replaced. -/
def readUniqueProjectedHolder632 (f : Source2) (p : ProjectionAt) (d : Impl2)
    (k : Nat) : Option (Where2 × Nat) := do
  let w ← d.wheres[k]?
  let (ri,r) ← getRole2 f w.role
  if w.args.contains (.var p.binder) &&
      (getMember r.declaration p.member).isSome &&
      w.named.elim true (fun s => s.1 == p.member) then
    some (w,ri)
  else none

/-- Reading one candidate holder is exact for the frozen independent
written predicate on that ordinal. No choice of active candidate or
runtime return is a premise of either direction. -/
theorem unique_projected_holder_exact632 (f : Source2) (p : ProjectionAt)
    (d : Impl2) (k : Nat) (w : Where2) (ri : Nat) :
    readUniqueProjectedHolder632 f p d k = some (w,ri) ↔
      RawProjectedHolder f p d k w ri := by
  constructor
  · intro h
    unfold readUniqueProjectedHolder632 at h
    obtain ⟨ww,atW,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j,r⟩,rr,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i seen
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have ok : (Pat.var p.binder ∈ ww.args ∧
          (getMember r.declaration p.member).isSome = true) ∧
          (ww.named = none ∨ ∃ e,ww.named = some (p.member,e)) := by
        simpa only [Bool.and_eq_true,List.contains_iff_mem,named_label_matches] using seen
      obtain ⟨⟨inArgs,membr⟩,named⟩ := ok
      cases hm : getMember r.declaration p.member with
      | none => simp [hm] at membr
      | some pair =>
        obtain ⟨n,df⟩ := pair
        exact ⟨atW,inArgs,⟨r,n,df,(multiRole_lookup_iff _ _ _ _).mp rr,
          (member_lookup_iff _ _ _ _).mp hm⟩,named⟩
    · contradiction
  · rintro ⟨atW,inArgs,⟨r,n,df,multi,member⟩,named⟩
    have role := (multiRole_lookup_iff _ _ _ _).mpr multi
    have slot := (member_lookup_iff _ _ _ _).mpr member
    have arg : w.args.contains (.var p.binder) = true := List.contains_iff_mem.mpr inArgs
    simp [readUniqueProjectedHolder632,atW,role,slot,arg,inArgs,(named_label_matches _ _).mpr named]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
