import Yulang.I143DefaultControls682
import Yulang.I143EnvelopeProducts682

/-! Explicit open-width record spines: same-label shadowing is first
occurrence in the source. No distinct-label or fixed payload premise. -/
namespace Yulang.I143.C683.RawFlat

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)

def labels (xs : List (Nat × α)) : List Nat := xs.map Prod.fst

def lookup (fallback : α) : List (Nat × α) → Nat → α
  | [], _ => fallback
  | (k,p)::xs, l => if l = k then p else lookup fallback xs l

def finite : List (Nat × T) → T
  | [] => .emptyRecord
  | (l,a)::xs => .record l a (finite xs)

def concrete : List (Nat × Ty) → Ty
  | [] => Common.emptyRecord
  | (l,a)::xs => Common.record l a (concrete xs)

theorem lookup_map (f : α → β) (fallback : α) (xs : List (Nat × α)) (l : Nat) :
    lookup (f fallback) (xs.map fun (k,a) => (k,f a)) l = f (lookup fallback xs l) := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨k,a⟩ := first
    by_cases h : l = k <;> simp [lookup,h,ih]

theorem labels_map (f : α → β) (xs : List (Nat × α)) :
    labels (xs.map fun (k,a) => (k,f a)) = labels xs := by
  induction xs with
  | nil => rfl
  | cons first rest ih => cases first; simp [labels] at *

theorem field (xs : List (Nat × T)) (l r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (finite xs) (.field l o) ↔
      (l ∈ labels xs ∧ l ∉ hidden) ∧ ProbeAt rowLe r e (lookup .top xs l) o := by
  induction xs with
  | nil => cases r <;> simp [finite,labels,MaskedProbeAt,MaskedProbeStep]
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
    MaskedProbeAt rowLe r e hidden (finite xs) (.optional l o) ↔
      ((l ∈ labels xs ∧ l ∉ hidden) ∧ ProbeAt rowLe r e (lookup .top xs l) o) ∨ o = .trivial := by
  induction xs with
  | nil => cases r <;> simp [finite,labels,MaskedProbeAt,MaskedProbeStep]
  | cons first tail ih =>
    obtain ⟨k,p⟩ := first
    by_cases eq : l = k
    · subst k
      by_cases seen : l ∉ hidden
      · have trivial : o = .trivial → ProbeAt rowLe r e p o := fun h => h ▸ CommonFinite.probeAt_trivial _ _
        have peel : MaskedProbeAt rowLe r e hidden (finite ((l,p)::tail)) (.optional l o) ↔
            ProbeAt rowLe r e p o := by
          cases r <;> simp [finite,seen,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
        rw [peel]
        simp only [labels,List.map_cons,List.mem_cons_self,seen,not_false_eq_true,and_true,true_and,lookup,ite_true]
        exact ⟨Or.inl,fun h => h.elim id trivial⟩
      · have earlier := ih
        cases r <;> simpa [finite,lookup,seen,MaskedProbeAt,MaskedProbeStep,← or_assoc] using
          (or_congr earlier (Iff.rfl (a := o = .trivial)))
    · have earlier := ih
      cases r <;> simpa [finite,labels,lookup,eq,MaskedProbeAt,MaskedProbeStep,← or_assoc] using
        (or_congr earlier (Iff.rfl (a := o = .trivial)))

theorem view (xs : List (Nat × T)) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (finite xs) o ↔
      MaskedProbeAt rowLe r e hidden (C682.FlatRecord.flat (lookup .top xs) (labels xs)) o := by
  cases o <;> try (cases xs <;> cases r <;> rfl)
  case field n p => exact (field xs n r e hidden p).trans (C682.FlatRecord.field_mask _ _ n r e hidden p).symm
  case optional n p => exact (optional xs n r e hidden p).trans (C682.FlatRecord.optional_mask _ _ n r e hidden p).symm

theorem observe_zero (xs : List (Nat × Ty)) :
    Common.observeTy 0 (concrete xs) = finite (xs.map fun (l,_) => (l,.bottom)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; exact congrArg (CommonFinite.Ty.record _ .bottom) ih

theorem observe_succ (xs : List (Nat × Ty)) (d : Nat) :
    Common.observeTy (d+1) (concrete xs) = finite (xs.map fun (l,p) => (l,Common.observeTy d p)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; exact congrArg (CommonFinite.Ty.record _ _) ih

theorem finite_probe_eq (xs : List (Nat × Ty)) (d r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (Common.observeTy d (concrete xs)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (C682.FlatRecord.concrete (lookup .top xs) (labels xs))) o := by
  cases d with
  | zero =>
    rw [observe_zero,C682.FlatRecord.observe_zero]
    have all (ys : List (Nat × Ty)) :
        finite (ys.map fun (l,_) => (l,.bottom)) = C682.FlatRecord.flat (fun _ => .bottom) (labels ys) := by
      induction ys with
      | nil => rfl
      | cons y ys ih => cases y; exact congrArg (CommonFinite.Ty.record _ .bottom) ih
    rw [all]
  | succ d =>
    rw [observe_succ,C682.FlatRecord.observe_succ]
    have h := view (xs.map fun (l,p) => (l,Common.observeTy d p)) r e [] o
    have pick : lookup (.top : T) (xs.map fun (l,p) => (l,Common.observeTy d p)) =
        fun l => Common.observeTy d (lookup .top xs l) := by
      funext l
      exact lookup_map (Common.observeTy d) (.top : Ty) xs l
    rw [labels_map,pick] at h
    cases r <;> exact h

theorem concrete_view (xs : List (Nat × Ty)) :
    Common.Equivalent (concrete xs) (C682.FlatRecord.concrete (lookup .top xs) (labels xs)) :=
  ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (finite_probe_eq xs d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (finite_probe_eq xs d r e o).mp h)⟩

end Yulang.I143.C683.RawFlat
