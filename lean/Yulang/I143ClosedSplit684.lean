import Yulang.I143SplitEnvelope684

/-! Fully closed intersections retain the union of mandatory labels, while
only common labels inherit a constraint on optional observations. -/
namespace Yulang.I143.C684.ClosedSplit

open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (flat profile)
open C683.OpenMeet (blend)
open C683.OpenOverlap (overlap mem_overlap)

theorem sub (as bs : List Nat) : ∀ l ∈ overlap as bs, l ∈ as ++ bs :=
  fun l h => List.mem_append_left _ ((mem_overlap as bs l).mp h).1

private theorem agreement (m c : List Nat) (included : ∀ l ∈ c, l ∈ m)
    (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O)
    (point : ∀ l ∈ m, ∀ o, ProbeAt rowLe r e (p l) o ↔ ProbeAt rowLe r e (q l) o) :
    MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) o ↔
      MaskedProbeAt rowLe r e hidden (SplitChannels.surface q m c) o := by
  unfold SplitChannels.surface
  rw [SplitChannels.mask_inter,SplitChannels.mask_inter]
  exact or_congr (C683.WidthUnionView.mask_agree true m m (fun _ => Iff.rfl) p q r e hidden o point)
    (C683.WidthUnionView.mask_agree true c c (fun _ => Iff.rfl) p q r e hidden o
      (fun l h => point l (included l h)))

set_option maxHeartbeats 2000000 in
theorem mask_exact (as bs : List Nat) (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.inter (flat true p as) (flat true q bs)) o ↔
      MaskedProbeAt rowLe r e hidden
        (SplitChannels.surface (blend (.inter · ·) as bs p q) (as ++ bs) (overlap as bs)) o := by
  cases o
  case field l x =>
    rw [SplitChannels.mask_inter,C683.WidthTable.field_mask,C683.WidthTable.field_mask,
      SplitChannels.field_mask _ _ _ (sub as bs),List.mem_append]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
      simp [blend,ma,mb,CommonFinite.probeAt_inter] <;> grind
  case optional l x =>
    rw [SplitChannels.mask_inter,C683.WidthTable.optional_mask,C683.WidthTable.optional_mask,
      SplitChannels.optional_mask _ _ _ (sub as bs)]
    unfold profile
    rw [mem_overlap]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> by_cases hit : l ∈ hidden <;>
      simp [blend,ma,mb,hit,CommonFinite.probeAt_inter] <;> grind
  all_goals cases r <;> cases as <;> cases bs <;>
    cases h : overlap _ _ <;> simp [SplitChannels.surface,flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_exact (as bs : List Nat) (p q : Nat → Ty) :
    Common.Equivalent (.inter (C683.WidthTable.concrete true p as) (C683.WidthTable.concrete true q bs))
      (SplitChannels.concrete (blend (.inter · ·) as bs p q) (as ++ bs) (overlap as bs)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (.inter (C683.WidthTable.concrete true p as)
        (C683.WidthTable.concrete true q bs))) o ↔
      ProbeAt rowLe r e (Common.observeTy d
        (SplitChannels.concrete (blend (.inter · ·) as bs p q) (as ++ bs) (overlap as bs))) o := by
    change ProbeAt rowLe r e (.inter (Common.observeTy d (C683.WidthTable.concrete true p as))
      (Common.observeTy d (C683.WidthTable.concrete true q bs))) o ↔ _
    cases d with
    | zero =>
      simp only [C683.WidthTable.observe_zero,SplitChannels.observe_zero]
      have first := mask_exact as bs (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have second := agreement (as ++ bs) (overlap as bs) (sub as bs)
        (blend (.inter · ·) as bs (fun _ => .bottom) (fun _ => .bottom)) (fun _ => .bottom) r e [] o
        (fun l _ x => by
          by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
            simp [blend,ma,mb,CommonFinite.probeAt_inter])
      cases r <;> exact first.trans second
    | succ d =>
      simp only [C683.WidthTable.observe_succ,SplitChannels.observe_succ]
      have eq : (fun l => Common.observeTy d (blend (.inter · ·) as bs p q l)) =
          blend (.inter · ·) as bs (fun l => Common.observeTy d (p l)) (fun l => Common.observeTy d (q l)) := by
        funext l
        by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> simp [blend,ma,mb] <;> rfl
      rw [eq]
      have probes := mask_exact as bs (fun l => Common.observeTy d (p l))
        (fun l => Common.observeTy d (q l)) r e [] o
      cases r <;> exact probes
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem payload_change (m c : List Nat) (sub : ∀ l ∈ c, l ∈ m) (p q : Nat → Ty)
    (same : ∀ l ∈ m, p l = q l) :
    SplitChannels.concrete p m c = SplitChannels.concrete q m c := by
  unfold SplitChannels.concrete
  rw [C683.WidthUnionView.concrete_pointwise true m p q same,
    C683.WidthUnionView.concrete_pointwise true c p q (fun l h => same l (sub l h))]

end Yulang.I143.C684.ClosedSplit
