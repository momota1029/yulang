import Yulang.I143RawFlat683

/-! Compare a default on a finite open-width spine to its exact raw
field representation. Presence and missing label have different
outcomes; neither changes the existing width/closed distinction. -/
namespace Yulang.I143.C683.OpenWidthDefault

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open C682.FlatRecord (flat)

private theorem prepend_mem (l : Nat) (ls : List Nat) (inList : l ∈ ls) (n : Nat) :
    n ∈ l :: ls ↔ n ∈ ls :=
  ⟨fun h => (List.mem_cons.mp h).elim (fun eq => eq ▸ inList) id,List.mem_cons_of_mem _⟩

/-- In the label-table view inserting another head with the *same*
payload at an already present label preserves all masked observations. -/
theorem duplicate (l r : Nat) (ls : List Nat) (inList : l ∈ ls)
    (p : Nat → T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (flat p (l::ls)) o ↔
      MaskedProbeAt rowLe r e hidden (flat p ls) o := by
  cases o <;> try (cases ls <;> cases r <;> rfl)
  case field n a => rw [C682.FlatRecord.field_mask,C682.FlatRecord.field_mask,prepend_mem l ls inList n]
  case optional n a => rw [C682.FlatRecord.optional_mask,C682.FlatRecord.optional_mask,prepend_mem l ls inList n]

theorem present (l r : Nat) (ls : List Nat) (inList : l ∈ ls)
    (p : Nat → T) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (flat p ls) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (flat p ls) o := by
  cases o <;> try (cases ls <;> cases r <;> rfl)
  case field n q =>
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have known : MaskedProbeAt rowLe r e hidden (flat p ls) (.field n .trivial) :=
        (C682.FlatRecord.field_mask p ls n r e hidden .trivial).mpr
          ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat p ls) fallback) (.field n q) ↔
          MaskedProbeAt rowLe r e hidden (flat p ls) (.optional n q) := by
        have peel' : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat p ls) fallback) (.field n q) ↔
            MaskedProbeAt rowLe r e hidden (flat p ls) (.optional n q) ∧
            (MaskedProbeAt rowLe r e hidden (flat p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback q) := by
          cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
        exact peel'.trans ⟨And.left,fun h => ⟨h,Or.inl known⟩⟩
      rw [peel,C682.FlatRecord.field_mask,C682.FlatRecord.optional_mask]
      constructor
      · rintro (pair|rfl)
        · exact pair
        · exact ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      · exact Or.inl
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]
  case optional n q =>
    have always := (C682.FlatRecord.optional_mask p ls n r e hidden q).mpr
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have known : MaskedProbeAt rowLe r e hidden (flat p ls) (.field n .trivial) :=
        (C682.FlatRecord.field_mask p ls n r e hidden .trivial).mpr
          ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat p ls) fallback) (.optional n q) ↔
          MaskedProbeAt rowLe r e hidden (flat p ls) (.optional n q) ∨ q = .trivial := by
        have peel' : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat p ls) fallback) (.optional n q) ↔
            (MaskedProbeAt rowLe r e hidden (flat p ls) (.optional n q) ∧
            (MaskedProbeAt rowLe r e hidden (flat p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback q)) ∨
            q = .trivial := by cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
        exact peel'.trans (or_congr ⟨And.left,fun h => ⟨h,Or.inl known⟩⟩ Iff.rfl)
      exact peel.trans ⟨fun h => h.elim id (fun eq => always (Or.inr eq)),Or.inl⟩
    · have peel : MaskedProbeAt rowLe r e hidden (.recordDefault l (flat p ls) fallback) (.optional n q) ↔
          MaskedProbeAt rowLe r e hidden (flat p ls) (.optional n q) ∨ q = .trivial := by
        cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]
      exact peel.trans ⟨fun h => h.elim id (fun eq => always (Or.inr eq)),Or.inl⟩

theorem concrete_present (l : Nat) (ls : List Nat) (has : l ∈ ls) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (C682.FlatRecord.concrete p ls) f)
      (C682.FlatRecord.concrete p ls) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (C682.FlatRecord.concrete p ls) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (C682.FlatRecord.concrete p ls)) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (C682.FlatRecord.concrete p ls))) o ↔ _
      rw [C682.FlatRecord.observe_zero]
      have h := duplicate l r ls has (fun _ => .bottom) e [] o
      cases r <;> exact h
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (C682.FlatRecord.concrete p ls)) (Common.observeTy d f)) o ↔ _
      rw [C682.FlatRecord.observe_succ]
      have h := present l r ls has (fun k => Common.observeTy d (p k)) (Common.observeTy d f) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem raw_present (l : Nat) (xs : List (Nat × Ty)) (has : l ∈ RawFlat.labels xs) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (RawFlat.concrete xs) f) (RawFlat.concrete xs) := by
  have advance := Common.common_default_congr l (RawFlat.concrete_view xs)
    ⟨Common.subtype_refl f,Common.subtype_refl f⟩
  have h := concrete_present l (RawFlat.labels xs) has (RawFlat.lookup .top xs) f
  have normal := RawFlat.concrete_view xs
  exact ⟨Common.subtype_trans advance.1 (Common.subtype_trans h.1 normal.2),
    Common.subtype_trans normal.1 (Common.subtype_trans h.2 advance.2)⟩

theorem raw_absent (l : Nat) (xs : List (Nat × Ty)) (abs : l ∉ RawFlat.labels xs) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (RawFlat.concrete xs) f)
      (Common.record l .top (RawFlat.concrete xs)) := by
  have advance := Common.common_default_congr l (RawFlat.concrete_view xs)
    ⟨Common.subtype_refl f,Common.subtype_refl f⟩
  have h := C682.DefaultControls.concrete_absent l (RawFlat.labels xs) abs (RawFlat.lookup .top xs) f
  have normal := RawFlat.concrete_view xs
  have back₁ := Common.common_record_mono l (Common.subtype_refl .top) normal.1
  have back₂ := Common.common_record_mono l (Common.subtype_refl .top) normal.2
  exact ⟨Common.subtype_trans advance.1 (Common.subtype_trans h.1 back₂),
    Common.subtype_trans back₁ (Common.subtype_trans h.2 advance.2)⟩

end Yulang.I143.C683.OpenWidthDefault
