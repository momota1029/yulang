import Yulang.GeneralDeclarativeI65I74I107OriginalCapture35Fixture555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeI65 (Binding DeepArgument DeepArguments DeepHead DeepRead SourceHead State ValueBind RowBind)
open GeneralDeclarativeWhere319 (Capture)

def SameCaptureBoundary555 (a b : Nat → Capture) : Prop :=
  ∀ n, (a n).lower = (b n).lower ∧ (a n).upper = (b n).upper

private theorem shift_value_binding_at_same_bounds555 {s : State} {a b : Capture} {l u}
    (lo : a.lower = b.lower) (hi : a.upper = b.upper)
    (bound : ValueBind s a l u) : ValueBind s b l u :=
  ⟨by simpa only [lo] using bound.lowToSlot,by simpa only [lo] using bound.slotToLow,
    by simpa only [hi] using bound.highToSlot,by simpa only [hi] using bound.slotToHigh⟩

private theorem shift_row_binding_at_same_bounds555 {s : State} {a b : Capture} {l u}
    (lo : a.lower = b.lower) (hi : a.upper = b.upper)
    (bound : RowBind s a l u) : RowBind s b l u :=
  ⟨by simpa only [lo] using bound.lowToSlot,by simpa only [lo] using bound.slotToLow,
    by simpa only [hi] using bound.highToSlot,by simpa only [hi] using bound.slotToHigh⟩

noncomputable def transportDeepReadAcrossCentreRenaming555 {s : State} {old fresh : Nat → Capture}
    (same : SameCaptureBoundary555 old fresh) {ctx pat lo hi xs}
    (read : DeepRead s old ctx pat lo hi xs) : DeepRead s fresh ctx pat lo hi xs := by
  refine DeepRead.rec (motive_1 := fun c p a b fs _ => DeepRead s fresh c p a b fs)
    (motive_2 := fun c ps pats a b fs _ => DeepArguments s fresh c ps pats a b fs)
    (motive_3 := fun c p pat a b fs _ => DeepArgument s fresh c p pat a b fs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ read
  · intro j lo hi c orig
    exact .bind (shift_value_binding_at_same_bounds555 (same j).1 (same j).2 orig)
  · intro c a b xs key pats ps use mode table orig ih
    exact .nominal use mode table ih
  · intro c; exact .nil
  · intro c p pat a b first ps pats as bs later orig remain h1 h2
    exact .cons h1 h2
  · intro c pat a b fs orig h; exact .covariantValue h
  · intro c pat b a fs orig h; exact .contravariantValue h
  · intro c pat first later a b origL origR h1 h2; exact .invariantValue h1 h2
  · intro pat c a b covered; exact .unusedValue covered
  · intro j c a b orig
    exact .covariantRow (shift_row_binding_at_same_bounds555 (same j).1 (same j).2 orig)
  · intro j c a b orig
    exact .contravariantRow (shift_row_binding_at_same_bounds555 (same j).1 (same j).2 orig)
  · intro j c a b l u
    exact .invariantRow (shift_row_binding_at_same_bounds555 (same j).1 (same j).2 l)
      (shift_row_binding_at_same_bounds555 (same j).1 (same j).2 u)
  · intro p c a b covered; exact .unusedRow covered

theorem deep_read_inhabitation_cannot_distinguish_centres_at_identical_endpoint_slots555
    {s : State} {a b : Nat → Capture} (same : SameCaptureBoundary555 a b) {ctx pat lo hi xs} :
    Nonempty (DeepRead s a ctx pat lo hi xs) ↔ Nonempty (DeepRead s b ctx pat lo hi xs) :=
  ⟨fun ⟨read⟩ => ⟨transportDeepReadAcrossCentreRenaming555 same read⟩,
    fun ⟨read⟩ => ⟨transportDeepReadAcrossCentreRenaming555
      (fun n => ⟨(same n).1.symm,(same n).2.symm⟩) read⟩⟩

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

def copyAt31_555 : Nat → Capture :=
  fun _ => { gap with center := 31 }

noncomputable def sameOriginalDeepReadAt31_555 :
    DeepRead s copyAt31_555 false pat (endpoint false) (endpoint true) actualLeafTape555 :=
  transportDeepReadAcrossCentreRenaming555 (old := fun _ => gap) (fresh := copyAt31_555)
    (fun _ => ⟨rfl,rfl⟩) readOuter

noncomputable def originalDeclaredHeadWithTheWrittenDeepReadsButAt31_555 : SourceHead s root decl :=
  .ordered copyAt31_555 (.cons (.declared window sameOriginalDeepReadAt31_555) .nil)

theorem the_same_original_endpoints_admit_both_recorded35_and_a_rebound31_in_the_old_head_shape555 :
    gap.center ≠ (copyAt31_555 8).center ∧
    Nonempty (DeepRead s (fun _ => gap) false pat (endpoint false) (endpoint true) actualLeafTape555) ∧
    Nonempty (DeepRead s copyAt31_555 false pat (endpoint false) (endpoint true) actualLeafTape555) ∧
    Nonempty (SourceHead s root decl) := by
  exact ⟨by decide,⟨readOuter⟩,⟨sameOriginalDeepReadAt31_555⟩,
    ⟨originalDeclaredHeadWithTheWrittenDeepReadsButAt31_555⟩⟩

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
