import Yulang.I143WidthRaw683

/-! Compare a default on a finite open-width spine to its exact raw
field representation. Presence and missing label have different
outcomes; neither changes the existing width/closed distinction. -/
namespace Yulang.I143.C683.WidthDefault

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open WidthTable (flat)

variable (closed : Bool)

private theorem prepend_mem (l : Nat) (ls : List Nat) (inList : l ∈ ls) (n : Nat) :
    n ∈ l :: ls ↔ n ∈ ls :=
  ⟨fun h => (List.mem_cons.mp h).elim (fun eq => eq ▸ inList) id,List.mem_cons_of_mem _⟩

/-- In the label-table view inserting another head with the *same*
payload at an already present label preserves all masked observations. -/
theorem duplicate (l r : Nat) (ls : List Nat) (inList : l ∈ ls)
    (p : Nat → T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (flat closed p (l::ls)) o ↔
      MaskedProbeAt rowLe r e hidden (flat closed p ls) o := by
  cases o <;> try (cases ls <;> cases closed <;> cases r <;> rfl)
  case field n a => rw [WidthTable.field_mask,WidthTable.field_mask,prepend_mem l ls inList n]
  case optional n a =>
    rw [WidthTable.optional_mask,WidthTable.optional_mask]
    simp only [WidthTable.profile,prepend_mem l ls inList n]

theorem present (l r : Nat) (ls : List Nat) (inList : l ∈ ls)
    (p : Nat → T) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (flat closed p ls) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (flat closed p ls) o := by
  cases o <;> try (cases ls <;> cases closed <;> cases r <;> rfl)
  case field n q =>
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have known : MaskedProbeAt rowLe r e hidden (flat closed p ls) (.field n .trivial) :=
        (WidthTable.field_mask closed p ls n r e hidden .trivial).mpr
          ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat closed p ls) fallback) (.field n q) ↔
          MaskedProbeAt rowLe r e hidden (flat closed p ls) (.optional n q) := by
        have peel' : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat closed p ls) fallback) (.field n q) ↔
            MaskedProbeAt rowLe r e hidden (flat closed p ls) (.optional n q) ∧
            (MaskedProbeAt rowLe r e hidden (flat closed p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback q) := by
          cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
        exact peel'.trans ⟨And.left,fun h => ⟨h,Or.inl known⟩⟩
      rw [peel,WidthTable.field_mask,WidthTable.optional_mask]
      constructor
      · unfold WidthTable.profile
        rintro (pair|bad|rfl)
        · exact pair
        · exact False.elim (bad.2.1 inList)
        · exact ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      · exact Or.inl
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]
  case optional n q =>
    have always := (WidthTable.optional_mask closed p ls n r e hidden q).mpr
    by_cases visible : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,free⟩ := visible
      have known : MaskedProbeAt rowLe r e hidden (flat closed p ls) (.field n .trivial) :=
        (WidthTable.field_mask closed p ls n r e hidden .trivial).mpr
          ⟨⟨inList,free⟩,CommonFinite.probeAt_trivial _ _⟩
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat closed p ls) fallback) (.optional n q) ↔
          MaskedProbeAt rowLe r e hidden (flat closed p ls) (.optional n q) ∨ q = .trivial := by
        have peel' : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat closed p ls) fallback) (.optional n q) ↔
            (MaskedProbeAt rowLe r e hidden (flat closed p ls) (.optional n q) ∧
            (MaskedProbeAt rowLe r e hidden (flat closed p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback q)) ∨
            q = .trivial := by cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free]
        exact peel'.trans (or_congr ⟨And.left,fun h => ⟨h,Or.inl known⟩⟩ Iff.rfl)
      exact peel.trans ⟨fun h => h.elim id (fun eq => always (Or.inr (Or.inr eq))),Or.inl⟩
    · have peel : MaskedProbeAt rowLe r e hidden (.recordDefault l (flat closed p ls) fallback) (.optional n q) ↔
          MaskedProbeAt rowLe r e hidden (flat closed p ls) (.optional n q) ∨ q = .trivial := by
        cases r <;> simp [MaskedProbeAt,MaskedProbeStep,visible]
      exact peel.trans ⟨fun h => h.elim id (fun eq => always (Or.inr (Or.inr eq))),Or.inl⟩

theorem concrete_present (l : Nat) (ls : List Nat) (has : l ∈ ls) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (WidthTable.concrete closed p ls) f)
      (WidthTable.concrete closed p ls) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (WidthTable.concrete closed p ls) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (WidthTable.concrete closed p ls)) o := by
    cases d with
    | zero =>
      change ProbeAt rowLe r e (.record l .bottom (Common.observeTy 0 (WidthTable.concrete closed p ls))) o ↔ _
      rw [WidthTable.observe_zero]
      have h := duplicate closed l r ls has (fun _ => .bottom) e [] o
      cases r <;> exact h
    | succ d =>
      change ProbeAt rowLe r e
        (.recordDefault l (Common.observeTy (d+1) (WidthTable.concrete closed p ls)) (Common.observeTy d f)) o ↔ _
      rw [WidthTable.observe_succ]
      have h := present closed l r ls has (fun k => Common.observeTy d (p k)) (Common.observeTy d f) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

/-- A closed known-absent field retains its fallback, including when
the other explicit field types depend on the quantified locals. -/
theorem missing_closed (l r : Nat) (ls : List Nat) (abs : l ∉ ls)
    (p : Nat → T) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (flat true p ls) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (.record l fallback (flat true p ls)) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases here : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,seen⟩ := here
      have no : ¬ MaskedProbeAt rowLe r e hidden (flat true p ls) (.field n .trivial) :=
        fun h => abs (((WidthTable.field_mask true p ls n r e hidden .trivial).mp h).1.1)
      have yes : MaskedProbeAt rowLe r e hidden (flat true p ls) (.optional n sub) :=
        (WidthTable.optional_mask true p ls n r e hidden sub).mpr (Or.inr (Or.inl ⟨rfl,abs,seen⟩))
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat true p ls) fallback) (.field n sub) ↔
          MaskedProbeAt rowLe r e hidden (flat true p ls) (.optional n sub) ∧
          (MaskedProbeAt rowLe r e hidden (flat true p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback sub) := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      rw [peel,iff_true_intro yes,iff_false_intro no,true_and,false_or]
      cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,here]
  case optional n sub =>
    by_cases here : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,seen⟩ := here
      have no : ¬ MaskedProbeAt rowLe r e hidden (flat true p ls) (.field n .trivial) :=
        fun h => abs (((WidthTable.field_mask true p ls n r e hidden .trivial).mp h).1.1)
      have yes : MaskedProbeAt rowLe r e hidden (flat true p ls) (.optional n sub) :=
        (WidthTable.optional_mask true p ls n r e hidden sub).mpr (Or.inr (Or.inl ⟨rfl,abs,seen⟩))
      have peel : MaskedProbeAt rowLe r e hidden (.recordDefault n (flat true p ls) fallback) (.optional n sub) ↔
          (MaskedProbeAt rowLe r e hidden (flat true p ls) (.optional n sub) ∧
          (MaskedProbeAt rowLe r e hidden (flat true p ls) (.field n .trivial) ∨ ProbeAt rowLe r e fallback sub)) ∨
          sub = .trivial := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      have right : MaskedProbeAt rowLe r e hidden (.record n fallback (flat true p ls)) (.optional n sub) ↔
          ProbeAt rowLe r e fallback sub := by
        cases r <;> simp [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,seen]
      rw [peel,right,iff_true_intro yes,iff_false_intro no,true_and,false_or]
      exact ⟨fun h => h.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,here]

theorem concrete_missing_closed (l : Nat) (ls : List Nat) (abs : l ∉ ls) (p : Nat → Ty) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (WidthTable.concrete true p ls) f)
      (Common.record l f (WidthTable.concrete true p ls)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (WidthTable.concrete true p ls) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record l f (WidthTable.concrete true p ls))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e (.recordDefault l (Common.observeTy (d+1) (WidthTable.concrete true p ls))
        (Common.observeTy d f)) o ↔ ProbeAt rowLe r e
        (.record l (Common.observeTy d f) (Common.observeTy (d+1) (WidthTable.concrete true p ls))) o
      rw [WidthTable.observe_succ]
      have h := missing_closed l r ls abs (fun n => Common.observeTy d (p n)) (Common.observeTy d f) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

theorem raw_present (l : Nat) (xs : List (Nat × Ty)) (has : l ∈ RawFlat.labels xs) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (WidthRaw.concrete closed xs) f) (WidthRaw.concrete closed xs) := by
  have advance := Common.common_default_congr l (WidthRaw.concrete_view closed xs)
    ⟨Common.subtype_refl f,Common.subtype_refl f⟩
  have h := concrete_present closed l (RawFlat.labels xs) has (RawFlat.lookup .top xs) f
  have normal := WidthRaw.concrete_view closed xs
  exact ⟨Common.subtype_trans advance.1 (Common.subtype_trans h.1 normal.2),
    Common.subtype_trans normal.1 (Common.subtype_trans h.2 advance.2)⟩

theorem raw_missing_closed (l : Nat) (xs : List (Nat × Ty)) (abs : l ∉ RawFlat.labels xs) (f : Ty) :
    Common.Equivalent (Common.recordDefault l (WidthRaw.concrete true xs) f)
      (Common.record l f (WidthRaw.concrete true xs)) := by
  have advance := Common.common_default_congr l (WidthRaw.concrete_view true xs)
    ⟨Common.subtype_refl f,Common.subtype_refl f⟩
  have h := concrete_missing_closed l (RawFlat.labels xs) abs (RawFlat.lookup .top xs) f
  have normal := WidthRaw.concrete_view true xs
  exact ⟨Common.subtype_trans advance.1 (Common.subtype_trans h.1
          (Common.common_record_mono l (Common.subtype_refl f) normal.2)),
    Common.subtype_trans (Common.common_record_mono l (Common.subtype_refl f) normal.1)
          (Common.subtype_trans h.2 advance.2)⟩

end Yulang.I143.C683.WidthDefault

namespace Yulang.I143.C683.WidthDefault

theorem open_spine (xs : List (Nat × Common.Ty)) :
    WidthRaw.concrete false xs = RawFlat.concrete xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; exact congrArg (Common.record _ _) ih

theorem raw_missing_open (l : Nat) (xs : List (Nat × Common.Ty))
    (abs : l ∉ RawFlat.labels xs) (f : Common.Ty) :
    Common.Equivalent (Common.recordDefault l (WidthRaw.concrete false xs) f)
      (Common.record l .top (WidthRaw.concrete false xs)) := by
  rw [open_spine]
  exact OpenWidthDefault.raw_absent l xs abs f

end Yulang.I143.C683.WidthDefault
