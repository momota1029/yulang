import Yulang.I143OpenEnvelope684

/-! The optional baseline of a mixed union is open, not closed. -/
namespace Yulang.I143.C684.MixedUnion
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (flat profile)
open C683.OpenMeet (blend)
open C683.OpenOverlap (overlap mem_overlap)
open OptionalOnly (mask_union)

theorem sub (as bs : List Nat) : ∀ l ∈ overlap as bs, l ∈ as :=
  fun l h => ((mem_overlap as bs l).mp h).1

private theorem agreement (m c : List Nat) (p q : Nat → T) (r : Nat) (e : E) (h : List Nat) (o : O)
    (point : ∀ l ∈ m ++ c, ∀ o, ProbeAt rowLe r e (p l) o ↔ ProbeAt rowLe r e (q l) o) :
    MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) o ↔
      MaskedProbeAt rowLe r e h (OpenOnly.surface q m c) o := by
  unfold OpenOnly.surface
  rw [SplitChannels.mask_inter,SplitChannels.mask_inter,mask_union,mask_union]
  exact or_congr
    (C683.WidthUnionView.mask_agree false m m (fun _ => Iff.rfl) p q r e h o
      (fun j hm => point j (List.mem_append_left _ hm)))
    (and_congr (C683.WidthUnionView.mask_agree false c c (fun _ => Iff.rfl) p q r e h o
      (fun j hc => point j (List.mem_append_right _ hc))) Iff.rfl)

set_option maxHeartbeats 2000000 in
theorem mask_exact (as bs : List Nat) (p q : Nat → T) (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.union (flat false p as) (flat true q bs)) o ↔
      MaskedProbeAt rowLe r e h
        (OpenOnly.surface (blend (.union · ·) as bs p q) (overlap as bs) as) o := by
  cases o
  case field l x =>
    rw [mask_union,C683.WidthTable.field_mask,C683.WidthTable.field_mask,
      OpenOnly.field_mask,mem_overlap]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
      simp [blend,ma,mb,CommonFinite.probeAt_union] <;> grind
  case optional l x =>
    rw [mask_union,C683.WidthTable.optional_mask,C683.WidthTable.optional_mask,
      OpenOnly.optional_mask _ _ _ (sub as bs)]
    unfold profile
    have trivialQ : x = .trivial → ProbeAt rowLe r e (q l) x :=
      fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> by_cases hit : l ∈ h <;>
      simp [blend,ma,mb,hit,CommonFinite.probeAt_union] <;> grind
  all_goals cases r <;> cases as <;> cases bs <;>
    cases h : overlap _ _ <;> simp [OpenOnly.surface,flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_exact (as bs : List Nat) (p q : Nat → Ty) :
    Common.Equivalent (.union (C683.WidthTable.concrete false p as) (C683.WidthTable.concrete true q bs))
      (OpenOnly.concrete (blend (.union · ·) as bs p q) (overlap as bs) as) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (.union (C683.WidthTable.concrete false p as)
        (C683.WidthTable.concrete true q bs))) o ↔
      ProbeAt rowLe r e (Common.observeTy d
        (OpenOnly.concrete (blend (.union · ·) as bs p q) (overlap as bs) as)) o := by
    change ProbeAt rowLe r e (.union (Common.observeTy d (C683.WidthTable.concrete false p as))
      (Common.observeTy d (C683.WidthTable.concrete true q bs))) o ↔ _
    cases d with
    | zero =>
      simp only [C683.WidthTable.observe_zero,OpenOnly.observe_zero]
      have first := mask_exact as bs (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have second := agreement (overlap as bs) as
        (blend (.union · ·) as bs (fun _ => .bottom) (fun _ => .bottom)) (fun _ => .bottom) r e [] o
        (fun l _ x => by
          by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
            simp [blend,ma,mb,CommonFinite.probeAt_union])
      cases r <;> exact first.trans second
    | succ d =>
      simp only [C683.WidthTable.observe_succ,OpenOnly.observe_succ]
      have eq : (fun l => Common.observeTy d (blend (.union · ·) as bs p q l)) =
          blend (.union · ·) as bs (fun l => Common.observeTy d (p l)) (fun l => Common.observeTy d (q l)) := by
        funext l
        by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> simp [blend,ma,mb] <;> rfl
      rw [eq]
      have probes := mask_exact as bs (fun l => Common.observeTy d (p l))
        (fun l => Common.observeTy d (q l)) r e [] o
      cases r <;> exact probes
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem payload_change (m c : List Nat) (p q : Nat → Ty)
    (same : ∀ l ∈ m ++ c, p l = q l) :
    OpenOnly.concrete p m c = OpenOnly.concrete q m c := by
  unfold OpenOnly.concrete
  rw [C683.WidthUnionView.concrete_pointwise false m p q (fun l h => same l (List.mem_append_left _ h)),
    C683.WidthUnionView.concrete_pointwise false c p q (fun l h => same l (List.mem_append_right _ h))]

end Yulang.I143.C684.MixedUnion
