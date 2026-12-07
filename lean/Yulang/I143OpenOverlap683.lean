import Yulang.I143WidthUnionView683

/-! Required-field overlap with open absence on each side of a one-sided label. -/
namespace Yulang.I143.C683.OpenOverlap

open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open WidthTable (flat profile)

private theorem masked_union (a b : T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.union a b) o ↔
      MaskedProbeAt rowLe r e hidden a o ∧ MaskedProbeAt rowLe r e hidden b o := by
  cases r <;> cases o <;> simp [MaskedProbeAt,MaskedProbeStep]

def overlap (as bs : List Nat) : List Nat := as.filter (fun l => decide (l ∈ bs))

theorem mem_overlap (as bs : List Nat) (l : Nat) : l ∈ overlap as bs ↔ l ∈ as ∧ l ∈ bs := by
  simp [overlap]

def Compatible (ca cb : Bool) (as bs : List Nat) : Prop :=
  (ca = true → ∀ l ∈ bs, l ∈ as) ∧ (cb = true → ∀ l ∈ as, l ∈ bs)

set_option maxHeartbeats 4000000 in
theorem mask_join (ca cb : Bool) (as bs : List Nat) (ok : Compatible ca cb as bs)
    (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.union (flat ca p as) (flat cb q bs)) o ↔
      MaskedProbeAt rowLe r e hidden (flat (ca && cb) (fun l => .union (p l) (q l)) (overlap as bs)) o := by
  rw [masked_union]
  cases o
  case field l x =>
    rw [WidthTable.field_mask,WidthTable.field_mask,WidthTable.field_mask,mem_overlap,CommonFinite.probeAt_union]
    grind
  case optional l x =>
    rw [WidthTable.optional_mask,WidthTable.optional_mask,WidthTable.optional_mask]
    unfold profile
    rw [mem_overlap,CommonFinite.probeAt_union]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> by_cases hit : l ∈ hidden <;>
      cases ca <;> cases cb <;> simp [ma,mb,hit]
    all_goals first | exact False.elim (ma (ok.1 rfl l mb)) | exact False.elim (mb (ok.2 rfl l ma)) | grind

  all_goals cases as <;> cases bs <;> cases ca <;> cases cb <;> cases r <;>
    cases h : overlap _ _ <;> simp [flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_join (ca cb : Bool) (as bs : List Nat) (ok : Compatible ca cb as bs)
    (p q : Nat → Ty) :
    Common.Equivalent (.union (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))
      (WidthTable.concrete (ca && cb) (fun l => .union (p l) (q l)) (overlap as bs)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (.union (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (WidthTable.concrete (ca && cb) (fun l => .union (p l) (q l)) (overlap as bs))) o := by
    change ProbeAt rowLe r e (.union (Common.observeTy d (WidthTable.concrete ca p as))
      (Common.observeTy d (WidthTable.concrete cb q bs))) o ↔ _
    cases d with
    | zero =>
      simp only [WidthTable.observe_zero]
      have first := mask_join ca cb as bs ok (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have second := WidthUnionView.mask_agree (ca && cb) (overlap as bs) (overlap as bs) (fun _ => Iff.rfl)
        (fun _ => .union .bottom .bottom) (fun _ => .bottom) r e [] o
        (fun _ _ x => by rw [CommonFinite.probeAt_union]; exact ⟨And.left,fun h => ⟨h,h⟩⟩)
      cases r <;> exact first.trans second
    | succ d =>
      simp only [WidthTable.observe_succ]
      have probes := mask_join ca cb as bs ok (fun l => Common.observeTy d (p l))
        (fun l => Common.observeTy d (q l)) r e [] o
      cases r <;> exact probes
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C683.OpenOverlap
