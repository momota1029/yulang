import Yulang.I143OptionalDefault684

/-! Installing a required field overwrites both channels on that label,
without modifying either channel on the rest of the layout. -/
namespace Yulang.I143.C684.OptionalPush

open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)

def overwrite {A : Type} (l : Nat) (f : A) (p : Nat → A) (j : Nat) : A :=
  if j = l then f else p j

theorem mask_exact (l r : Nat) (p : Nat → T) (f : T) (m c : List Nat)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.record l f (OptionalOnly.surface p m c)) o ↔
      MaskedProbeAt rowLe r e h (OptionalOnly.surface (overwrite l f p) (l::m) (l::c)) o := by
  cases o
  case field j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (OptionalOnly.surface p m c)) (.field j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (OptionalOnly.surface p m c) (.field j o) := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    rw [step,OptionalOnly.field_mask,OptionalOnly.field_mask]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,free]
    · simp [overwrite,eq]
  case optional j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (OptionalOnly.surface p m c)) (.optional j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (OptionalOnly.surface p m c) (.optional j o) ∨ o = .trivial := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    rw [step,OptionalOnly.optional_mask,OptionalOnly.optional_mask]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,profile,free]
      exact fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
    · simp [overwrite,profile,eq,or_assoc]
  all_goals cases r <;> cases m <;> cases c <;>
    simp [OptionalOnly.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_exact (l : Nat) (p : Nat → Ty) (f : Ty) (m c : List Nat) :
    Common.Equivalent (Common.record l f (OptionalOnly.concrete p m c))
      (OptionalOnly.concrete (overwrite l f p) (l::m) (l::c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l f (OptionalOnly.concrete p m c))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (OptionalOnly.concrete (overwrite l f p) (l::m) (l::c))) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (OptionalOnly.concrete p m c))) o ↔ _
      simp only [OptionalOnly.observe_zero]
      have h : overwrite l (.bottom : T) (fun _ => .bottom) = fun _ => .bottom := by
        funext j; simp [overwrite]
      have k := mask_exact l r (fun _ => .bottom) .bottom m c e [] o
      rw [h] at k
      cases r <;> exact k
    | succ d =>
      change ProbeAt rowLe r e
        (.record l (Common.observeTy d f) (Common.observeTy (d+1) (OptionalOnly.concrete p m c))) o ↔ _
      simp only [OptionalOnly.observe_succ]
      have eq : (fun j => Common.observeTy d (overwrite l f p j)) =
          overwrite l (Common.observeTy d f) (fun j => Common.observeTy d (p j)) := by
        funext j
        by_cases h : j = l <;> simp [overwrite,h]
      rw [eq]
      have k := mask_exact l r (fun j => Common.observeTy d (p j)) (Common.observeTy d f) m c e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.OptionalPush
