import Yulang.I143WidthTable683

/-! The exact positional width marker is retained in raw record spines. -/
namespace Yulang.I143.C683.WidthRaw

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)
open RawFlat (lookup labels labels_map lookup_map)

def finite (closed : Bool) : List (Nat × T) → T
  | [] => if closed then .exactEmpty else .emptyRecord
  | (l,a)::xs => .record l a (finite closed xs)

def concrete (closed : Bool) : List (Nat × Ty) → Ty
  | [] => if closed then Common.exactEmpty else Common.emptyRecord
  | (l,a)::xs => Common.record l a (concrete closed xs)

variable (closed : Bool)

theorem field (xs : List (Nat × T)) (l r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (finite closed xs) (.field l o) ↔
      (l ∈ labels xs ∧ l ∉ hidden) ∧ ProbeAt rowLe r e (lookup .top xs l) o := by
  induction xs with
  | nil => cases closed <;> cases r <;> simp [finite,labels,MaskedProbeAt,MaskedProbeStep]
  | cons first tail ih =>
    obtain ⟨k,p⟩ := first
    by_cases eq : l = k
    · subst k
      by_cases seen : l ∉ hidden
      · cases r <;> simp [finite,labels,lookup,seen,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
      · have earlier := ih
        cases r <;> simp [finite,lookup,seen,MaskedProbeAt,MaskedProbeStep] at earlier ⊢ <;> exact earlier
    · have earlier := ih
      cases r <;> simp [finite,labels,lookup,eq,MaskedProbeAt,MaskedProbeStep] at earlier ⊢ <;> exact earlier

theorem optional (xs : List (Nat × T)) (l r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (finite closed xs) (.optional l o) ↔
      WidthTable.profile closed (labels xs) l hidden (ProbeAt rowLe r e (lookup .top xs l) o) o := by
  induction xs with
  | nil => cases closed <;> cases r <;> simp [finite,labels,WidthTable.profile,MaskedProbeAt,MaskedProbeStep]
  | cons first tail ih =>
    obtain ⟨k,p⟩ := first
    by_cases here : l = k ∧ k ∉ hidden
    · obtain ⟨rfl,abs⟩ := here
      have step : MaskedProbeAt rowLe r e hidden (finite closed ((l,p)::tail)) (.optional l o) ↔
          ProbeAt rowLe r e p o := by
        cases r <;> simp [finite,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,abs]
      rw [step]
      simp only [WidthTable.profile,labels,List.map_cons,List.mem_cons_self,abs,not_false_eq_true,
        true_and,not_true_eq_false,false_and,false_or,and_false,lookup,ite_true]
      exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _)⟩
    · have eq : (l ∈ labels ((k,p)::tail) ∧ l ∉ hidden) ↔ l ∈ labels tail ∧ l ∉ hidden := by
        constructor
        · rintro ⟨m,abs⟩
          exact ⟨(List.mem_cons.mp m).resolve_left (fun h => here ⟨h, (show l = k from h) ▸ abs⟩),abs⟩
        · rintro ⟨m,abs⟩
          exact ⟨List.mem_cons_of_mem _ m,abs⟩
      have missing : (l ∉ labels ((k,p)::tail) ∧ l ∉ hidden) ↔ l ∉ labels tail ∧ l ∉ hidden := by
        constructor
        · exact fun h => ⟨fun m => h.1 (List.mem_cons_of_mem _ m),h.2⟩
        · rintro ⟨away,free⟩
          exact ⟨fun m => away ((eq.mp ⟨m,free⟩).1),free⟩
      have first : (l ∈ labels tail ∧ l ∉ hidden) ∧ ProbeAt rowLe r e (lookup .top ((k,p)::tail) l) o ↔
          (l ∈ labels tail ∧ l ∉ hidden) ∧ ProbeAt rowLe r e (lookup .top tail l) o := by
        by_cases h : l = k
        · have not : ¬ l ∉ hidden := fun free => here ⟨h,h ▸ free⟩
          simp [not]
        · simp [lookup,h]
      have expand : WidthTable.profile closed (labels ((k,p)::tail)) l hidden
          (ProbeAt rowLe r e (lookup .top ((k,p)::tail) l) o) o ↔
          WidthTable.profile closed (labels tail) l hidden (ProbeAt rowLe r e (lookup .top tail l) o) o := by
        unfold WidthTable.profile
        rw [eq,missing,first]
      have peel : MaskedProbeAt rowLe r e hidden (finite closed ((k,p)::tail)) (.optional l o) ↔
          MaskedProbeAt rowLe r e hidden (finite closed tail) (.optional l o) ∨ o = .trivial := by
        cases r <;> simp only [finite,MaskedProbeAt,MaskedProbeStep,here,↓reduceIte]
      rw [expand]
      simpa only [WidthTable.profile,or_assoc,or_self] using (peel.trans (or_congr ih Iff.rfl))

theorem view (xs : List (Nat × T)) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (finite closed xs) o ↔
      MaskedProbeAt rowLe r e hidden (WidthTable.flat closed (lookup .top xs) (labels xs)) o := by
  cases o <;> try (cases xs <;> cases closed <;> cases r <;> rfl)
  case field n p => exact (field closed xs n r e hidden p).trans (WidthTable.field_mask closed _ _ n r e hidden p).symm
  case optional n p => exact (optional closed xs n r e hidden p).trans (WidthTable.optional_mask closed _ _ n r e hidden p).symm

theorem observe_zero (xs : List (Nat × Ty)) :
    Common.observeTy 0 (concrete closed xs) = finite closed (xs.map fun (l,_) => (l,.bottom)) := by
  induction xs with
  | nil => cases closed <;> rfl
  | cons a xs ih => cases a; exact congrArg (CommonFinite.Ty.record _ .bottom) ih

theorem observe_succ (xs : List (Nat × Ty)) (d : Nat) :
    Common.observeTy (d+1) (concrete closed xs) = finite closed (xs.map fun (l,p) => (l,Common.observeTy d p)) := by
  induction xs with
  | nil => cases closed <;> rfl
  | cons a xs ih => cases a; exact congrArg (CommonFinite.Ty.record _ _) ih

theorem finite_probe_eq (xs : List (Nat × Ty)) (d r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (Common.observeTy d (concrete closed xs)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (WidthTable.concrete closed (lookup .top xs) (labels xs))) o := by
  cases d with
  | zero =>
    rw [observe_zero,WidthTable.observe_zero]
    have all (ys : List (Nat × Ty)) :
        finite closed (ys.map fun (l,_) => (l,.bottom)) = WidthTable.flat closed (fun _ => .bottom) (labels ys) := by
      induction ys with
      | nil => cases closed <;> rfl
      | cons y ys ih => cases y; exact congrArg (CommonFinite.Ty.record _ .bottom) ih
    rw [all]
  | succ d =>
    rw [observe_succ,WidthTable.observe_succ]
    have h := view closed (xs.map fun (l,p) => (l,Common.observeTy d p)) r e [] o
    have pick : lookup (.top : T) (xs.map fun (l,p) => (l,Common.observeTy d p)) =
        fun l => Common.observeTy d (lookup .top xs l) := by
      funext l
      exact lookup_map (Common.observeTy d) (.top : Ty) xs l
    rw [labels_map,pick] at h
    cases r <;> exact h

theorem concrete_view (xs : List (Nat × Ty)) :
    Common.Equivalent (concrete closed xs) (WidthTable.concrete closed (lookup .top xs) (labels xs)) :=
  ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (finite_probe_eq closed xs d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (finite_probe_eq closed xs d r e o).mp h)⟩

end Yulang.I143.C683.WidthRaw
