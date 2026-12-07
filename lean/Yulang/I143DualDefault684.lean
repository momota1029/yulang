import Yulang.I143DualPush684

/-! All four default cases for one shared-payload, two-channel profile.
In the optional-only case the old optional probe and the real fallback both
constrain the inserted field. -/
namespace Yulang.I143.C684.DualDefault
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)

open OptionalDefault (select selectTy)

theorem selected (m c : List Nat) (l r : Nat) (e : E) (h : List Nat) (free : l ∉ h)
    (p : Bool → Nat → T) (f : T) (fit : DualChannels.Fit p m c r) (o : O) :
    (MaskedProbeAt rowLe r e h (DualChannels.surface p m c) (.optional l o) ∧
      (MaskedProbeAt rowLe r e h (DualChannels.surface p m c) (.field l .trivial) ∨ ProbeAt rowLe r e f o)) ↔
      ProbeAt rowLe r e (select .bottom (.union · ·) m c l (p true l) f) o := by
  rw [DualChannels.optional_mask _ _ _ _ _ fit,DualChannels.field_mask]
  have trv : o = .trivial → ProbeAt rowLe r e (p true l) o :=
    fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
  by_cases hm : l ∈ m <;> by_cases hc : l ∈ c <;>
    simp [select,profile,hm,hc,free,CommonFinite.probeAt_union,CommonFinite.probeAt_bottom] <;> grind

theorem mask_exact (m c : List Nat) (l r : Nat) (p : Bool → Nat → T) (f : T) (fit : DualChannels.Fit p m c r) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.recordDefault l (DualChannels.surface p m c) f) o ↔
      MaskedProbeAt rowLe r e h
        (.record l (select .bottom (.union · ·) m c l (p true l) f) (DualChannels.surface p m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h free p f fit o
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]
  case optional j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h free p f fit o
      have widen :
          (ProbeAt rowLe r e (select .bottom (.union · ·) m c j (p true j) f) o ∨ o = .trivial) ↔
          ProbeAt rowLe r e (select .bottom (.union · ·) m c j (p true j) f) o :=
        ⟨fun z => z.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have k' := (or_congr k Iff.rfl).trans widen
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k'
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]

theorem concrete_exact (m c : List Nat) (l : Nat) (p : Bool → Nat → Ty) (f : Ty)
    (fit : DualChannels.Coherent p m c) :
    Common.Equivalent (Common.recordDefault l (DualChannels.concrete p m c) f)
      (Common.record l (selectTy m c l (p true l) f) (DualChannels.concrete p m c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (DualChannels.concrete p m c) f)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (Common.record l (selectTy m c l (p true l) f)
        (DualChannels.concrete p m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (DualChannels.concrete p m c)) (Common.observeTy d f)) o ↔
        ProbeAt rowLe r e (.record l (Common.observeTy d (selectTy m c l (p true l) f))
          (Common.observeTy (d+1) (DualChannels.concrete p m c))) o
      have eq : Common.observeTy d (selectTy m c l (p true l) f) =
        select .bottom (.union · ·) m c l (Common.observeTy d (p true l)) (Common.observeTy d f) := by
        by_cases hm : l ∈ m <;> by_cases hc : l ∈ c <;>
          simp [selectTy,select,hm,hc] <;> rfl
      rw [DualChannels.observe_succ,eq]
      have k := mask_exact m c l r (fun opt j => Common.observeTy d (p opt j)) (Common.observeTy d f) (DualChannels.fit_observed d r _ _ _ fit) e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.DualDefault
