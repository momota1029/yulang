import CycleFinal660
import OrdinaryReady

open C656OrdinaryData
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660

/-- Two file sets admitting the same retained producer can both attest
a token only at its same physical position. Window validity is still
required independently in each file set. -/
theorem two_originals_agree_on_retained_token660
    {f g : List OriginalFile} {p : PreludePacket} {o : I122.Origin} {t : String}
    {a b : FileSite} (x : PreludeTokenWritten f p o t a)
    (y : PreludeTokenWritten g p o t b) : a = b := by
  obtain ⟨d,atD,_,eq,_⟩ := x
  obtain ⟨e,atE,_,eq',_⟩ := y
  have same := Option.some.inj (atD.symm.trans atE)
  cases same
  exact eq.trans eq'.symm

theorem two_originals_agree_on_retained_child660
    {f g : List OriginalFile} {p : PreludePacket} {c : GroundChild}
    {a b : ChildTokens654} (x : ChildTokensWritten f p c a)
    (y : ChildTokensWritten g p c b) : a = b := by
  have h₁ := two_originals_agree_on_retained_token660 x.1 y.1
  have h₂ := two_originals_agree_on_retained_token660 x.2 y.2
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

theorem two_originals_agree_on_all_release_tokens660
    {f g : List OriginalFile} {p : PreludePacket} {a b : ReleaseTokens654}
    (x : ReleaseTokensWritten f p a) (y : ReleaseTokensWritten g p b) : a = b := by
  have h₁ := two_originals_agree_on_retained_child660 x.1 y.1
  have h₂ := two_originals_agree_on_retained_child660 x.2 y.2
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

/-- The exact two original bundles retain not just a successful
release but the same four original file-qualified token windows. -/
theorem archived_and_inserted_where_have_same_release_bytes660 :
    ∃ p r : ScopedTypedWhere654, ∃ t : ReleaseTokens654,
      TypedElectionWritten files q p ∧ TypedElectionWritten bundle q r ∧
      p.decision = .rejectedK2 ∧ p.prelude = r.prelude ∧
      ReleaseTokensWritten files p.prelude t ∧ ReleaseTokensWritten bundle r.prelude t := by
  obtain ⟨p,t,typed,k2,left,_,_,_,_⟩ := original_joint_k2_certificate660
  obtain ⟨r,u,prior,_,_,right,_⟩ := C656OrdinaryReady.actual_ordinary_ready656
  have a := (original_prelude_exact _ _ _).mpr typed.2.2.2.1
  have b := (original_prelude_exact _ _ _).mpr prior.2.2.2.1
  rw [unchanged_prelude] at a
  have eq := Option.some.inj (a.symm.trans b)
  have left' : ReleaseTokensWritten files r.prelude t := eq ▸ left
  have bytes := two_originals_agree_on_all_release_tokens660 left' right
  exact ⟨p,r,t,typed,prior,k2,eq,left,bytes.symm ▸ right⟩

#print axioms two_originals_agree_on_retained_token660
#print axioms two_originals_agree_on_all_release_tokens660
#print axioms archived_and_inserted_where_have_same_release_bytes660
end C660
