import Yulang.I143StrongResume685

namespace Yulang.I143.C685.UsedFallback
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open Yulang.I143.C684

private theorem selected (m c : List Nat) (l r : Nat) (e : E) (h : List Nat)
    (sub : ∀ j ∈ m, j ∈ c) (notM : l ∉ m) (hit : l ∈ c) (free : l ∉ h)
    (p : Nat → T) (f : T) (o : O)
    (below : ProbeAt rowLe r e (p l) o → ProbeAt rowLe r e f o) :
    (MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) (.optional l o) ∧
      (MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) (.field l .trivial) ∨
        ProbeAt rowLe r e f o)) ↔ ProbeAt rowLe r e (p l) o := by
  rw [OpenOnly.optional_mask _ _ _ sub,OpenOnly.field_mask]
  simp [profile,hit,notM,free]
  have tr : o = .trivial → ProbeAt rowLe r e (p l) o :=
    fun h => h ▸ CommonFinite.probeAt_trivial _ _
  exact ⟨fun h => h.1.elim id tr,fun h => ⟨Or.inl h,below h⟩⟩

theorem exact_mask (m c : List Nat) (l r : Nat) (p : Nat → T) (f : T)
    (sub : ∀ j ∈ m, j ∈ c) (notM : l ∉ m) (hit : l ∈ c)
    (below : CommonFinite.ProducerLeAt rowLe r f (p l)) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.recordDefault l (OpenOnly.surface p m c) f) o ↔
      MaskedProbeAt rowLe r e h (.record l (p l) (OpenOnly.surface p m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub notM hit free p f o
        ((producerLeAt_iff_probe _ _ _).mp below e o)
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]
  case optional j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub notM hit free p f o
        ((producerLeAt_iff_probe _ _ _).mp below e o)
      have widen :
          (ProbeAt rowLe r e (p j) o ∨ o = .trivial) ↔ ProbeAt rowLe r e (p j) o :=
        ⟨fun z => z.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have k' := (or_congr k Iff.rfl).trans widen
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k'
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]

theorem exact_concrete (m c : List Nat) (l : Nat) (p : Nat → Ty) (f : Ty)
    (sub : ∀ j ∈ m, j ∈ c) (notM : l ∉ m) (hit : l ∈ c) (below : Common.Subtype f (p l)) :
    Common.Equivalent (Common.recordDefault l (OpenOnly.concrete p m c) f)
      (Common.record l (p l) (OpenOnly.concrete p m c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (OpenOnly.concrete p m c) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record l (p l) (OpenOnly.concrete p m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (OpenOnly.concrete p m c)) (Common.observeTy d f)) o ↔
        ProbeAt rowLe r e (.record l (Common.observeTy d (p l))
          (Common.observeTy (d+1) (OpenOnly.concrete p m c))) o
      rw [OpenOnly.observe_succ]
      have k := exact_mask m c l r (fun j => Common.observeTy d (p j))
        (Common.observeTy d f) sub notM hit (below d r) e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C685.UsedFallback
