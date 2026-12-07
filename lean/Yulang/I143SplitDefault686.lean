import Yulang.I143SplitOpenMeet686

namespace Yulang.I143.C686.SplitDefault
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open Yulang.I143.C684
open SplitOpenMeet (surface concrete field_read optional_read observe_succ)

private theorem selected (m c : List Nat) (l r : Nat) (e : E) (h : List Nat)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m) (free : l ∉ h)
    (p q : Nat → T) (f : T) (o : O)
    (below : ProbeAt rowLe r e (p l) o → ProbeAt rowLe r e (q l) o) :
    (MaskedProbeAt rowLe r e h (surface p q m c) (.optional l o) ∧
      (MaskedProbeAt rowLe r e h (surface p q m c) (.field l .trivial) ∨
        ProbeAt rowLe r e f o)) ↔ ProbeAt rowLe r e (q l) o := by
  rw [optional_read _ _ _ _ sub _ _ _ _ _ (fun _ => below),field_read]
  simp [profile,sub l required,required,free]
  exact fun eq => eq ▸ CommonFinite.probeAt_trivial _ _

theorem exact_mask (m c : List Nat) (l r : Nat) (p q : Nat → T) (f : T)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m)
    (e : E) (h : List Nat) (o : O)
    (below : ∀ t, ProbeAt rowLe r e (p l) t → ProbeAt rowLe r e (q l) t) :
    MaskedProbeAt rowLe r e h (.recordDefault l (surface p q m c) f) o ↔
      MaskedProbeAt rowLe r e h (.record l (q l) (surface p q m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub required free p q f o (below o)
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]
  case optional j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub required free p q f o (below o)
      have widen :
          (ProbeAt rowLe r e (q j) o ∨ o = .trivial) ↔ ProbeAt rowLe r e (q j) o :=
        ⟨fun z => z.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have k' := (or_congr k Iff.rfl).trans widen
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k'
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]

theorem exact_concrete (m c : List Nat) (l : Nat) (p q : Nat → Ty) (f : Ty)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m) (below : Common.Subtype (q l) (p l)) :
    Common.Equivalent (Common.recordDefault l (concrete p q m c) f)
      (Common.record l (q l) (concrete p q m c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (concrete p q m c) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record l (q l) (concrete p q m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (concrete p q m c)) (Common.observeTy d f)) o ↔
        ProbeAt rowLe r e (.record l (Common.observeTy d (q l))
          (Common.observeTy (d+1) (concrete p q m c))) o
      rw [observe_succ]
      have k := exact_mask m c l r (fun j => Common.observeTy d (p j))
        (fun j => Common.observeTy d (q j)) (Common.observeTy d f) sub required e [] o
        (fun t h => (producerLeAt_iff_probe _ _ _).mp (below d r) e t h)
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem split_changes_required_read (f : Ty) :
    ¬ Common.Equivalent (Common.recordDefault 1 OpenMeetBarrier.source f) OpenMeetBarrier.source := by
  rintro ⟨_,back⟩
  have observes : ProbeAt rowLe 0 OpenMeetBarrier.env
      (Common.observeTy 1 (Common.recordDefault 1 OpenMeetBarrier.source f))
      (.field 1 (.base .unit)) := by
    change ProbeAt rowLe 0 OpenMeetBarrier.env (Common.observeTy 1 OpenMeetBarrier.source)
        (.optional 1 (.base .unit)) ∧
      (ProbeAt rowLe 0 OpenMeetBarrier.env (Common.observeTy 1 OpenMeetBarrier.source)
        (.field 1 .trivial) ∨ ProbeAt rowLe 0 OpenMeetBarrier.env (Common.observeTy 0 f) (.base .unit))
    exact ⟨OpenMeetBarrier.observed.2.1,Or.inl OpenMeetBarrier.observed.1⟩
  exact OpenMeetBarrier.observed.2.2
    ((producerLeAt_iff_probe _ _ _).mp (back 1 0) OpenMeetBarrier.env (.field 1 (.base .unit)) observes)

end Yulang.I143.C686.SplitDefault
