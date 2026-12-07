import Yulang.I143HandlerComparison686

namespace Yulang.I143.C686.RequiredDefault
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open Yulang.I143.C684

private theorem selected (m c : List Nat) (l r : Nat) (e : E) (h : List Nat)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m) (free : l ∉ h)
    (p : Nat → T) (f : T) (o : O) :
    (MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) (.optional l o) ∧
      (MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) (.field l .trivial) ∨
        ProbeAt rowLe r e f o)) ↔ ProbeAt rowLe r e (p l) o := by
  rw [OpenOnly.optional_mask _ _ _ sub,OpenOnly.field_mask]
  simp [profile,sub l required,required,free]
  exact fun eq => eq ▸ CommonFinite.probeAt_trivial _ _

theorem exact_mask (m c : List Nat) (l r : Nat) (p : Nat → T) (f : T)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.recordDefault l (OpenOnly.surface p m c) f) o ↔
      MaskedProbeAt rowLe r e h (.record l (p l) (OpenOnly.surface p m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub required free p f o
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]
  case optional j o =>
    by_cases a : j = l ∧ l ∉ h
    · obtain ⟨rfl,free⟩ := a
      have k := selected m c j r e h sub required free p f o
      have widen :
          (ProbeAt rowLe r e (p j) o ∨ o = .trivial) ↔ ProbeAt rowLe r e (p j) o :=
        ⟨fun z => z.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have k' := (or_congr k Iff.rfl).trans widen
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using k'
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,a]

theorem exact_concrete (m c : List Nat) (l : Nat) (p : Nat → Ty) (f : Ty)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m)  :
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
        (Common.observeTy d f) sub required e [] o
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩


theorem already_mask (m c : List Nat) (l r : Nat) (p : Nat → T) 
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.record l (p l) (OpenOnly.surface p m c)) o ↔
      MaskedProbeAt rowLe r e h (OpenOnly.surface p m c) o := by
  rw [OpenPush.mask_exact l r p (p l) m c sub]
  have cells : OpenPush.overwrite l (p l) p = p := by
    funext j
    by_cases same : j = l <;> simp [OpenPush.overwrite,same]
  have inM (j : Nat) : (j ∈ l :: m) ↔ j ∈ m :=
    ⟨fun h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ required) id,List.mem_cons_of_mem _⟩
  have inC (j : Nat) : (j ∈ l :: c) ↔ j ∈ c :=
    ⟨fun h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ sub l required) id,List.mem_cons_of_mem _⟩
  rw [cells]
  cases o
  case field j o => rw [OpenOnly.field_mask,OpenOnly.field_mask,inM]
  case optional j o =>
    rw [OpenOnly.optional_mask _ _ _ (OpenPush.push_sub _ _ _ sub),OpenOnly.optional_mask _ _ _ sub]
    simp only [profile,inC]
  all_goals cases r <;> cases m <;> cases c <;>
    simp [OpenOnly.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

theorem redundant (m c : List Nat) (l : Nat) (p : Nat → Ty) (f : Ty)
    (sub : ∀ j ∈ m, j ∈ c) (required : l ∈ m) :
    Common.Equivalent (Common.recordDefault l (OpenOnly.concrete p m c) f) (OpenOnly.concrete p m c) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l (p l) (OpenOnly.concrete p m c))) o ↔
        ProbeAt rowLe r e (Common.observeTy d (OpenOnly.concrete p m c)) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (OpenOnly.concrete p m c))) o ↔ _
      rw [OpenOnly.observe_zero]
      have k := already_mask m c l r (fun _ => .bottom) sub required e [] o
      cases r <;> exact k
    | succ d =>
      change ProbeAt rowLe r e (.record l (Common.observeTy d (p l))
        (Common.observeTy (d+1) (OpenOnly.concrete p m c))) o ↔ _
      rw [OpenOnly.observe_succ]
      have k := already_mask m c l r (fun j => Common.observeTy d (p j)) sub required e [] o
      cases r <;> exact k
  exact Common.equivalent_trans (exact_concrete m c l p f sub required)
    ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
      fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C686.RequiredDefault
