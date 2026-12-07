import Yulang.I143EnvelopeReindex682

/-! Two more laws in the existing Common observation model. These are
not a change to the compiled default recognizer. -/
namespace Yulang.I143.C682.DefaultControls

open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open CovariantChannels (E O)
open C681.Rectangles (T)

theorem absent_flat (l r : Nat) (ls : List Nat) (missing : l ∉ ls)
    (p : Nat → T) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (FlatRecord.flat p ls) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (.record l .top (FlatRecord.flat p ls)) o := by
  cases o <;> try (cases r <;> rfl)
  case field n o =>
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have field (x : O) : ¬ MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.field n x) :=
        fun h => missing (((FlatRecord.field_mask p ls n r e hidden x).mp h).1.1)
      have opt : MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.optional n o) ↔ o = .trivial := by
        rw [FlatRecord.optional_mask]
        simp [missing]
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (FlatRecord.flat p ls) fallback) (.field n o) ↔
          MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.optional n o) ∧
          (MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback o) := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
      rw [peel,opt,iff_false_intro (field .trivial),false_or]
      cases r <;> cases o <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]
  case optional n o =>
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have field (x : O) : ¬ MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.field n x) :=
        fun h => missing (((FlatRecord.field_mask p ls n r e hidden x).mp h).1.1)
      have opt : MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.optional n o) ↔ o = .trivial := by
        rw [FlatRecord.optional_mask]
        simp [missing]
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (FlatRecord.flat p ls) fallback) (.optional n o) ↔
          (MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.optional n o) ∧
          (MaskedProbeAt rowLe r e hidden (FlatRecord.flat p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback o)) ∨
          o = .trivial := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
      rw [peel,opt,iff_false_intro (field .trivial),false_or]
      cases r <;> cases o <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]

theorem same_field (l r : Nat) (p f : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (.record l p .emptyRecord) f) o ↔
      MaskedProbeAt rowLe r e hidden (.record l p .emptyRecord) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases yes : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := yes
      cases r <;> simp [MaskedProbeAt,MaskedProbeStep,free]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,yes]
  case optional n sub =>
    by_cases yes : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := yes
      cases r <;> cases sub <;> simp [MaskedProbeAt,MaskedProbeStep,free]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,yes]

theorem duplicate_at_zero (l r : Nat) (p : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.record l p (.record l p .emptyRecord)) o ↔
      MaskedProbeAt rowLe r e hidden (.record l p .emptyRecord) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases yes : n = l ∧ l ∉ hidden <;>
      cases r <;> simp [MaskedProbeAt,MaskedProbeStep,yes]
  case optional n sub =>
    by_cases yes : n = l ∧ l ∉ hidden <;>
      cases r <;> simp [MaskedProbeAt,MaskedProbeStep,yes]

theorem concrete_same (l : Nat) (p f : Ty) :
    Common.Equivalent (Common.recordDefault l (Common.required l p) f) (Common.required l p) := by
  have every (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (Common.required l p) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.required l p)) o := by
    cases d with
    | zero =>
      have h := duplicate_at_zero l r .bottom e [] o
      cases r <;> exact h
    | succ d =>
      have h := same_field l r (Common.observeTy d p) (Common.observeTy d f) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (every d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (every d r e o).mp h)⟩

theorem concrete_absent (l : Nat) (ls : List Nat) (missing : l ∉ ls) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (FlatRecord.concrete p ls) f)
      (Common.record l .top (FlatRecord.concrete p ls)) := by
  have every (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (FlatRecord.concrete p ls) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record l .top (FlatRecord.concrete p ls))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e (.recordDefault l (Common.observeTy (d+1) (FlatRecord.concrete p ls))
        (Common.observeTy d f)) o ↔ ProbeAt rowLe r e
        (.record l .top (Common.observeTy (d+1) (FlatRecord.concrete p ls))) o
      rw [FlatRecord.observe_succ]
      have byMask := absent_flat l r ls missing (fun a => Common.observeTy d (p a))
        (Common.observeTy d f) e [] o
      cases r <;> exact byMask
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (every d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (every d r e o).mp h)⟩

end Yulang.I143.C682.DefaultControls
