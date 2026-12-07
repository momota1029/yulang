import Yulang.I143UnionFrame683

/-! Equal effective labels, not author order. In a contextual
observation a union requires both branches' tests, so closedness
of equal-label spines combines by conjunction. -/
namespace Yulang.I143.C683.WidthUnionView

open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open WidthTable (flat profile)

private theorem masked_union (a b : T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.union a b) o ↔
      MaskedProbeAt rowLe r e hidden a o ∧ MaskedProbeAt rowLe r e hidden b o := by
  cases r <;> cases o <;> simp [MaskedProbeAt,MaskedProbeStep]

theorem mask_agree (closed : Bool) (as bs : List Nat) (same : ∀ l, l ∈ as ↔ l ∈ bs)
    (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O)
    (pointwise : ∀ l ∈ as, ∀ x, ProbeAt rowLe r e (p l) x ↔ ProbeAt rowLe r e (q l) x) :
    MaskedProbeAt rowLe r e hidden (flat closed p as) o ↔
      MaskedProbeAt rowLe r e hidden (flat closed q bs) o := by
  cases o <;> try (cases as <;> cases bs <;> cases closed <;> cases r <;> rfl)
  case field l x =>
    rw [WidthTable.field_mask,WidthTable.field_mask,← same l]
    by_cases h : l ∈ as
    · rw [pointwise l h x]
    · simp [h]
  case optional l x =>
    rw [WidthTable.optional_mask,WidthTable.optional_mask]
    unfold profile
    rw [← same l]
    by_cases h : l ∈ as
    · rw [pointwise l h x]
    · simp [h]

theorem mask_join (ca cb : Bool) (as bs : List Nat) (same : ∀ l, l ∈ as ↔ l ∈ bs)
    (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.union (flat ca p as) (flat cb q bs)) o ↔
      MaskedProbeAt rowLe r e hidden (flat (ca && cb) (fun l => .union (p l) (q l)) as) o := by
  rw [masked_union]
  cases o
  case field l x =>
    rw [WidthTable.field_mask,WidthTable.field_mask,WidthTable.field_mask,← same l,CommonFinite.probeAt_union]
    grind
  case optional l x =>
    rw [WidthTable.optional_mask,WidthTable.optional_mask,WidthTable.optional_mask]
    unfold profile
    rw [← same l,CommonFinite.probeAt_union]
    by_cases mem : l ∈ as <;> by_cases hit : l ∈ hidden <;> cases ca <;> cases cb <;>
      simp [mem,hit] <;> grind

  all_goals cases as <;> cases bs <;> cases ca <;> cases cb <;> cases r <;>
    simp [flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_join (ca cb : Bool) (as bs : List Nat) (same : ∀ l, l ∈ as ↔ l ∈ bs)
    (p q : Nat → Ty) :
    Common.Equivalent (.union (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))
      (WidthTable.concrete (ca && cb) (fun l => .union (p l) (q l)) as) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (.union (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (WidthTable.concrete (ca && cb) (fun l => .union (p l) (q l)) as)) o := by
    change ProbeAt rowLe r e (.union (Common.observeTy d (WidthTable.concrete ca p as))
      (Common.observeTy d (WidthTable.concrete cb q bs))) o ↔ _
    cases d with
    | zero =>
      simp only [WidthTable.observe_zero]
      have first := mask_join ca cb as bs same (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have second := mask_agree (ca && cb) as as (fun _ => Iff.rfl)
        (fun _ => .union .bottom .bottom) (fun _ => .bottom) r e [] o
        (fun _ _ x => by rw [CommonFinite.probeAt_union]; exact ⟨And.left,fun h => ⟨h,h⟩⟩)
      cases r <;> exact first.trans second
    | succ d =>
      simp only [WidthTable.observe_succ]
      have probes := mask_join ca cb as bs same (fun l => Common.observeTy d (p l))
        (fun l => Common.observeTy d (q l)) r e [] o
      cases r <;> exact probes
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem concrete_pointwise (closed : Bool) (as : List Nat) (p q : Nat → Ty)
    (same : ∀ l ∈ as,p l = q l) : WidthTable.concrete closed p as = WidthTable.concrete closed q as := by
  induction as with
  | nil => rfl
  | cons k ks ih =>
    change Common.record k (p k) (WidthTable.concrete closed p ks) =
      Common.record k (q k) (WidthTable.concrete closed q ks)
    rw [same k List.mem_cons_self,ih (fun l m => same l (List.mem_cons_of_mem _ m))]

end Yulang.I143.C683.WidthUnionView
