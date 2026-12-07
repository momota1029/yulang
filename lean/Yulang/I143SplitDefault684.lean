import Yulang.I143ClosedSplit684

/-! A default on a label missing in both channels keeps the actual fallback
without distributing an arbitrary default over an intersection. -/
namespace Yulang.I143.C684.SplitDefault
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)

theorem missing_closed (l r : Nat) (m c : List Nat)
    (included : ∀ j ∈ c, j ∈ m) (abs : l ∉ m)
    (p : Nat → T) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (SplitChannels.surface p m c) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (.record l fallback (SplitChannels.surface p m c)) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases here : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,seen⟩ := here
      have no : ¬ MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.field n .trivial) :=
        fun h => abs (((SplitChannels.field_mask p m c included n r e hidden .trivial).mp h).1.1)
      have yes : MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.optional n sub) :=
        (SplitChannels.optional_mask p m c included n r e hidden sub).mpr (Or.inr (Or.inl ⟨rfl,fun mem => abs (included n mem),seen⟩))
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (SplitChannels.surface p m c) fallback) (.field n sub) ↔
          MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.optional n sub) ∧
          (MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.field n .trivial) ∨ ProbeAt rowLe r e fallback sub) := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      rw [peel,iff_true_intro yes,iff_false_intro no,true_and,false_or]
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,here]
  case optional n sub =>
    by_cases here : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,seen⟩ := here
      have no : ¬ MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.field n .trivial) :=
        fun h => abs (((SplitChannels.field_mask p m c included n r e hidden .trivial).mp h).1.1)
      have yes : MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.optional n sub) :=
        (SplitChannels.optional_mask p m c included n r e hidden sub).mpr (Or.inr (Or.inl ⟨rfl,fun mem => abs (included n mem),seen⟩))
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (SplitChannels.surface p m c) fallback) (.optional n sub) ↔
          (MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.optional n sub) ∧
          (MaskedProbeAt rowLe r e hidden (SplitChannels.surface p m c) (.field n .trivial) ∨ ProbeAt rowLe r e fallback sub)) ∨
          sub = .trivial := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      have right : MaskedProbeAt rowLe r e hidden (.record n fallback (SplitChannels.surface p m c)) (.optional n sub) ↔
          ProbeAt rowLe r e fallback sub := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      rw [peel,right,iff_true_intro yes,iff_false_intro no,true_and,false_or]
      exact ⟨fun h => h.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,here]

theorem concrete_missing (l : Nat) (m c : List Nat)
    (sub : ∀ j ∈ c, j ∈ m) (abs : l ∉ m) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (SplitChannels.concrete p m c) f)
      (Common.record l f (SplitChannels.concrete p m c)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (SplitChannels.concrete p m c) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record l f (SplitChannels.concrete p m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (SplitChannels.concrete p m c)) (Common.observeTy d f)) o ↔ _
      change _ ↔ ProbeAt rowLe r e
        (.record l (Common.observeTy d f) (Common.observeTy (d+1) (SplitChannels.concrete p m c))) o
      rw [SplitChannels.observe_succ]
      have h := missing_closed l r m c sub abs (fun n => Common.observeTy d (p n)) (Common.observeTy d f) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem record_inter_mask (l : Nat) (f a b : T) (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.record l f (.inter a b)) o ↔
      MaskedProbeAt rowLe r e h (.inter (.record l f a) (.record l f b)) o := by
  cases o <;> cases r <;> simp [MaskedProbeAt,MaskedProbeStep]
  all_goals split <;> simp_all <;> grind

theorem record_inter (l : Nat) (f a b : Ty) :
    Common.Equivalent (Common.record l f (.inter a b))
      (.inter (Common.record l f a) (Common.record l f b)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l f (.inter a b))) o ↔
        ProbeAt rowLe r e (Common.observeTy d (.inter (Common.record l f a) (Common.record l f b))) o := by
    cases d with
    | zero =>
      have h := record_inter_mask l .bottom (Common.observeTy 0 a) (Common.observeTy 0 b) r e [] o
      cases r <;> exact h
    | succ d =>
      have h := record_inter_mask l (Common.observeTy d f) (Common.observeTy (d+1) a) (Common.observeTy (d+1) b) r e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.SplitDefault
