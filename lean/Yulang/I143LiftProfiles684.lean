import Yulang.I143DualDefault684

/-! Bridges from the older tied closed profiles to the independent channels. -/
namespace Yulang.I143.C684.LiftProfiles
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)

private theorem flat_mask (p : Nat → T) (m : List Nat) (r : Nat)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (C683.WidthTable.flat true p m) o ↔
      MaskedProbeAt rowLe r e h (OptionalOnly.surface p m m) o := by
  cases o
  case field l x => rw [C683.WidthTable.field_mask,OptionalOnly.field_mask]
  case optional l x => rw [C683.WidthTable.optional_mask,OptionalOnly.optional_mask]
  all_goals cases r <;> cases m <;>
    simp [OptionalOnly.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem flat (p : Nat → Ty) (m : List Nat) :
    Common.Equivalent (C683.WidthTable.concrete true p m) (OptionalOnly.concrete p m m) := by
  have h (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (C683.WidthTable.concrete true p m)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (OptionalOnly.concrete p m m)) o := by
    cases d with
    | zero =>
      rw [C683.WidthTable.observe_zero,OptionalOnly.observe_zero]
      have hp := flat_mask (fun _ => .bottom) m r e [] o
      cases r <;> exact hp
    | succ d =>
      rw [C683.WidthTable.observe_succ,OptionalOnly.observe_succ]
      have hp := flat_mask (fun l => Common.observeTy d (p l)) m r e [] o
      cases r <;> exact hp
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mpr p),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mp p)⟩

private theorem split_mask (p : Nat → T) (m c : List Nat) (incl : ∀ l ∈ c, l ∈ m)
    (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (SplitChannels.surface p m c) o ↔
      MaskedProbeAt rowLe r e h (OptionalOnly.surface p m c) o := by
  cases o
  case field l x => rw [SplitChannels.field_mask _ _ _ incl,OptionalOnly.field_mask]
  case optional l x => rw [SplitChannels.optional_mask _ _ _ incl,OptionalOnly.optional_mask]
  all_goals cases r <;> cases m <;> cases c <;>
    simp [SplitChannels.surface,OptionalOnly.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem split (p : Nat → Ty) (m c : List Nat) (incl : ∀ l ∈ c, l ∈ m) :
    Common.Equivalent (SplitChannels.concrete p m c) (OptionalOnly.concrete p m c) := by
  have h (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (SplitChannels.concrete p m c)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (OptionalOnly.concrete p m c)) o := by
    cases d with
    | zero =>
      rw [SplitChannels.observe_zero,OptionalOnly.observe_zero]
      have hp := split_mask (fun _ => .bottom) m c incl r e [] o
      cases r <;> exact hp
    | succ d =>
      rw [SplitChannels.observe_succ,OptionalOnly.observe_succ]
      have hp := split_mask (fun l => Common.observeTy d (p l)) m c incl r e [] o
      cases r <;> exact hp
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mpr p),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mp p)⟩

end Yulang.I143.C684.LiftProfiles
