import Yulang.I143SplitOpenPiece686

namespace Yulang.I143.C686.SplitOpenPush
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open C684.OpenPush (overwrite push_sub)
open SplitOpenMeet (surface concrete observe_zero observe_succ field_read optional_read)
open SplitOpenCompare (Dominates const_dom)

theorem mask_exact (l r : Nat) (p q : Nat → T) (f : T) (m c : List Nat)
    (sub : ∀ j ∈ m, j ∈ c) (dom : Dominates r m p q) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.record l f (surface p q m c)) o ↔
      MaskedProbeAt rowLe r e h (surface (overwrite l f p) (overwrite l f q) (l::m) (l::c)) o := by
  cases o
  case field j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (surface p q m c)) (.field j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (surface p q m c) (.field j o) := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    rw [step,field_read,field_read]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,free]
    · simp [overwrite,eq]
  case optional j o =>
    have step :
        MaskedProbeAt rowLe r e h (.record l f (surface p q m c)) (.optional j o) ↔
          if j = l ∧ l ∉ h then ProbeAt rowLe r e f o
          else MaskedProbeAt rowLe r e h (surface p q m c) (.optional j o) ∨ o = .trivial := by
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    have shifted : Dominates r (l::m) (overwrite l f p) (overwrite l f q) := by
      intro k lm x t hp
      by_cases same : k = l
      · subst k
        simpa [overwrite] using hp
      · have hm := (List.mem_cons.mp lm).resolve_left same
        simpa [overwrite,same] using dom k hm x t (by simpa [overwrite,same] using hp)
    rw [step,optional_read _ _ _ _ sub _ _ _ _ _ (fun hm => dom j hm e o),
      optional_read _ _ _ _ (push_sub _ _ _ sub) _ _ _ _ _ (fun hm => shifted j hm e o)]
    by_cases eq : j = l
    · subst j
      by_cases free : l ∈ h <;> simp [overwrite,profile,free]
      exact fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
    · simp [overwrite,profile,eq]
  all_goals cases r <;> cases m <;> cases c <;>
    simp [surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem concrete_exact (l : Nat) (p q : Nat → Ty) (f : Ty) (m c : List Nat)
    (sub : ∀ j ∈ m, j ∈ c) (dom : ∀ j ∈ m, Common.Subtype (q j) (p j)) :
    Common.Equivalent (Common.record l f (concrete p q m c))
      (concrete (overwrite l f p) (overwrite l f q) (l::m) (l::c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l f (concrete p q m c))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (concrete (overwrite l f p) (overwrite l f q) (l::m) (l::c))) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (concrete p q m c))) o ↔ _
      simp only [observe_zero]
      have eq : overwrite l (.bottom : T) (fun _ => .bottom) = fun _ => .bottom := by
        funext j
        simp [overwrite]
      have k := mask_exact l r (fun _ => .bottom) (fun _ => .bottom) .bottom m c sub
        (const_dom r m .bottom) e [] o
      rw [eq] at k
      cases r <;> exact k
    | succ d =>
      change ProbeAt rowLe r e
        (.record l (Common.observeTy d f) (Common.observeTy (d+1) (concrete p q m c))) o ↔ _
      simp only [observe_succ]
      have eq (x : Nat → Ty) : (fun j => Common.observeTy d (overwrite l f x j)) =
          overwrite l (Common.observeTy d f) (fun j => Common.observeTy d (x j)) := by
        funext j
        by_cases h : j = l <;> simp [overwrite,h]
      rw [eq,eq]
      have k := mask_exact l r (fun j => Common.observeTy d (p j)) (fun j => Common.observeTy d (q j))
        (Common.observeTy d f) m c sub (SplitOpenEnvelope.from_subtype d r m p q dom) e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C686.SplitOpenPush
