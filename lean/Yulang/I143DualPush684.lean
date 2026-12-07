import Yulang.I143DualCombine684

/-! Installing a required field overwrites both channels on that label,
without modifying either channel on the rest of the layout. -/
namespace Yulang.I143.C684.DualPush

open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)

def overwrite {A : Type} (l : Nat) (f : A) (p : Bool → Nat → A) (opt : Bool) (j : Nat) : A :=
  if j = l then f else p opt j

theorem fit_push (l : Nat) (p : Bool → Nat → T) (f : T) (m c : List Nat) (r : Nat)
    (fit : DualChannels.Fit p m c r) :
    DualChannels.Fit (overwrite l f p) (l :: m) (l :: c) r := by
  intro j hm hc e o src
  by_cases same : j = l
  · simpa [overwrite,same] using src
  · have hm' := (List.mem_cons.mp hm).resolve_left same
    have hc' := (List.mem_cons.mp hc).resolve_left same
    exact (by simpa [overwrite,same] using fit j hm' hc' e o (by simpa [overwrite,same] using src))

theorem coherent_push (l : Nat) (p : Bool → Nat → Ty) (f : Ty) (m c : List Nat)
    (fit : DualChannels.Coherent p m c) :
    DualChannels.Coherent (overwrite l f p) (l :: m) (l :: c) := by
  intro j hm hc
  by_cases same : j = l
  · simp [overwrite,same,Common.subtype_refl]
  · simpa [overwrite,same] using fit j ((List.mem_cons.mp hm).resolve_left same) ((List.mem_cons.mp hc).resolve_left same)

theorem mask_exact (l r : Nat) (p : Bool → Nat → T) (f : T) (m c : List Nat) (fit : DualChannels.Fit p m c r)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.record l f (DualChannels.surface p m c)) o ↔
      MaskedProbeAt rowLe r e h (DualChannels.surface (overwrite l f p) (l::m) (l::c)) o := by
  cases o
  case field j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (DualChannels.surface p m c)) (.field j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (DualChannels.surface p m c) (.field j o) := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    rw [step,DualChannels.field_mask,DualChannels.field_mask]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,free]
    · simp [overwrite,eq]
  case optional j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (DualChannels.surface p m c)) (.optional j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (DualChannels.surface p m c) (.optional j o) ∨ o = .trivial := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    rw [step,DualChannels.optional_mask _ _ _ _ _ fit,DualChannels.optional_mask _ _ _ _ _ (fit_push _ _ _ _ _ _ fit)]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,profile,free]
      exact fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
    · simp [overwrite,profile,eq,or_assoc]
  all_goals cases r <;> cases m <;> cases c <;>
    simp [DualChannels.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_exact (l : Nat) (p : Bool → Nat → Ty) (f : Ty) (m c : List Nat)
    (fit : DualChannels.Coherent p m c) :
    Common.Equivalent (Common.record l f (DualChannels.concrete p m c))
      (DualChannels.concrete (overwrite l f p) (l::m) (l::c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l f (DualChannels.concrete p m c))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (DualChannels.concrete (overwrite l f p) (l::m) (l::c))) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (DualChannels.concrete p m c))) o ↔ _
      simp only [DualChannels.observe_zero]
      have h : overwrite l (.bottom : T) (fun _ _ => .bottom) = fun _ _ => .bottom := by
        funext opt j; simp [overwrite]
      have k := mask_exact l r (fun _ _ => .bottom) .bottom m c (DualChannels.fit_constant _ _ _ _) e [] o
      rw [h] at k
      cases r <;> exact k
    | succ d =>
      change ProbeAt rowLe r e
        (.record l (Common.observeTy d f) (Common.observeTy (d+1) (DualChannels.concrete p m c))) o ↔ _
      simp only [DualChannels.observe_succ]
      have eq : (fun opt j => Common.observeTy d (overwrite l f p opt j)) =
          overwrite l (Common.observeTy d f) (fun opt j => Common.observeTy d (p opt j)) := by
        funext opt j
        by_cases h : j = l <;> simp [overwrite,h]
      rw [eq]
      have k := mask_exact l r (fun opt j => Common.observeTy d (p opt j)) (Common.observeTy d f) m c (DualChannels.fit_observed d r _ _ _ fit) e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.DualPush
