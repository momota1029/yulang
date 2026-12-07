import Yulang.I143OpenOverlap683
import Yulang.I143WidthInterView683

/-! A meet retains both label sets when every one-sided label faces open absence. -/
namespace Yulang.I143.C683.OpenMeet

open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open WidthTable (flat profile)

private theorem masked_inter (a b : T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.inter a b) o ↔
      MaskedProbeAt rowLe r e hidden a o ∨ MaskedProbeAt rowLe r e hidden b o := by
  cases r <;> cases o <;> simp [MaskedProbeAt,MaskedProbeStep]

open OpenOverlap (Compatible)

def blend {A : Type} (meet : A → A → A) (as bs : List Nat) (p q : Nat → A) (l : Nat) : A :=
  if l ∈ as then
    if l ∈ bs then meet (p l) (q l) else p l
  else q l

set_option maxHeartbeats 4000000 in
theorem mask_meet (ca cb : Bool) (as bs : List Nat) (ok : Compatible ca cb as bs)
    (p q : Nat → T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.inter (flat ca p as) (flat cb q bs)) o ↔
      MaskedProbeAt rowLe r e hidden (flat (ca || cb) (blend (.inter · ·) as bs p q) (as ++ bs)) o := by
  rw [masked_inter]
  cases o
  case field l x =>
    rw [WidthTable.field_mask,WidthTable.field_mask,WidthTable.field_mask,List.mem_append]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
      simp [blend,ma,mb,CommonFinite.probeAt_inter] <;> grind
  case optional l x =>
    rw [WidthTable.optional_mask,WidthTable.optional_mask,WidthTable.optional_mask]
    unfold profile
    rw [List.mem_append]
    by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> by_cases hit : l ∈ hidden <;>
      cases ca <;> cases cb <;> simp [blend,ma,mb,hit,CommonFinite.probeAt_inter]
    all_goals first | exact False.elim (ma (ok.1 rfl l mb)) | exact False.elim (mb (ok.2 rfl l ma)) | grind

  all_goals cases as <;> cases bs <;> cases ca <;> cases cb <;> cases r <;>
    simp [flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_meet (ca cb : Bool) (as bs : List Nat) (ok : Compatible ca cb as bs)
    (p q : Nat → Ty) :
    Common.Equivalent (.inter (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))
      (WidthTable.concrete (ca || cb) (blend (.inter · ·) as bs p q) (as ++ bs)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (.inter (WidthTable.concrete ca p as) (WidthTable.concrete cb q bs))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (WidthTable.concrete (ca || cb) (blend (.inter · ·) as bs p q) (as ++ bs))) o := by
    change ProbeAt rowLe r e (.inter (Common.observeTy d (WidthTable.concrete ca p as))
      (Common.observeTy d (WidthTable.concrete cb q bs))) o ↔ _
    cases d with
    | zero =>
      simp only [WidthTable.observe_zero]
      have first := mask_meet ca cb as bs ok (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have second := WidthUnionView.mask_agree (ca || cb) (as ++ bs) (as ++ bs) (fun _ => Iff.rfl)
        (blend (.inter · ·) as bs (fun _ => .bottom) (fun _ => .bottom)) (fun _ => .bottom) r e [] o
        (fun l _ x => by
          by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;>
            simp [blend,ma,mb,CommonFinite.probeAt_inter])
      cases r <;> exact first.trans second
    | succ d =>
      simp only [WidthTable.observe_succ]
      have eq : (fun l => Common.observeTy d (blend (.inter · ·) as bs p q l)) =
          blend (.inter · ·) as bs (fun l => Common.observeTy d (p l)) (fun l => Common.observeTy d (q l)) := by
        funext l
        by_cases ma : l ∈ as <;> by_cases mb : l ∈ bs <;> simp [blend,ma,mb] <;> rfl
      rw [eq]
      have probes := mask_meet ca cb as bs ok (fun l => Common.observeTy d (p l))
        (fun l => Common.observeTy d (q l)) r e [] o
      cases r <;> exact probes
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C683.OpenMeet
