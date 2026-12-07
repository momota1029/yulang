import Yulang.I143ClosedUnion684

/-! All four default cases for one shared-payload, two-channel profile.
In the optional-only case the old optional probe and the real fallback both
constrain the inserted field. -/
namespace Yulang.I143.C684.OptionalDefault
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)

def select {A : Type} (least : A) (join : A → A → A)
    (m c : List Nat) (l : Nat) (current f : A) : A :=
  if l ∈ m then
    if l ∈ c then current else least
  else
    if l ∈ c then join current f else f

theorem selected (m c : List Nat) (l r : Nat) (e : E) (h : List Nat) (free : l ∉ h)
    (p : Nat → T) (f : T) (o : O) :
    (MaskedProbeAt rowLe r e h (OptionalOnly.surface p m c) (.optional l o) ∧
      (MaskedProbeAt rowLe r e h (OptionalOnly.surface p m c) (.field l .trivial) ∨ ProbeAt rowLe r e f o)) ↔
      ProbeAt rowLe r e (select .bottom (.union · ·) m c l (p l) f) o := by
  rw [OptionalOnly.optional_mask,OptionalOnly.field_mask]
  have tr := CommonFinite.probeAt_trivial (leRow := rowLe) r (p l) (env := e)
  have trv : o = .trivial → ProbeAt rowLe r e (p l) o :=
    fun eq => eq ▸ CommonFinite.probeAt_trivial _ _
  by_cases hm : l ∈ m <;> by_cases hc : l ∈ c <;>
    simp [select,profile,hm,hc,free,tr,CommonFinite.probeAt_union,CommonFinite.probeAt_bottom] <;> grind

theorem mask_exact (m c : List Nat) (l r : Nat) (p : Nat → T) (f : T) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.recordDefault l (OptionalOnly.surface p m c) f) o ↔
      MaskedProbeAt rowLe r e h
        (.record l (select .bottom (.union · ·) m c l (p l) f) (OptionalOnly.surface p m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h free p f o
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]
  case optional j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h free p f o
      have widen :
          (ProbeAt rowLe r e (select .bottom (.union · ·) m c j (p j) f) o ∨ o = .trivial) ↔
          ProbeAt rowLe r e (select .bottom (.union · ·) m c j (p j) f) o :=
        ⟨fun z => z.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have k' := (or_congr k Iff.rfl).trans widen
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k'
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]

def selectTy (m c : List Nat) (l : Nat) (p f : Ty) : Ty :=
  select .bottom (.union · ·) m c l p f

theorem concrete_exact (m c : List Nat) (l : Nat) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (OptionalOnly.concrete p m c) f)
      (Common.record l (selectTy m c l (p l) f) (OptionalOnly.concrete p m c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (OptionalOnly.concrete p m c) f)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (Common.record l (selectTy m c l (p l) f)
        (OptionalOnly.concrete p m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (OptionalOnly.concrete p m c)) (Common.observeTy d f)) o ↔
        ProbeAt rowLe r e (.record l (Common.observeTy d (selectTy m c l (p l) f))
          (Common.observeTy (d+1) (OptionalOnly.concrete p m c))) o
      have eq : Common.observeTy d (selectTy m c l (p l) f) =
        select .bottom (.union · ·) m c l (Common.observeTy d (p l)) (Common.observeTy d f) := by
        by_cases hm : l ∈ m <;> by_cases hc : l ∈ c <;>
          simp [selectTy,select,hm,hc] <;> rfl
      rw [OptionalOnly.observe_succ,eq]
      have k := mask_exact m c l r (fun j => Common.observeTy d (p j)) (Common.observeTy d f) e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.OptionalDefault
