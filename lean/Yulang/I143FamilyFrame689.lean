import Yulang.I143SymbolicRename689

/-! Local family generalization on a frame with explicit ambient
support. The support is source environment provenance, not a solver
answer. A captured family center is kept fixed; a fresh center has an
independent instantiation for each use. -/
namespace Yulang.I143.C689.FamilyFrame
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

abbrev Frame (n : Nat) := List (Fin n)
def Extends (captured : Frame n) (ambient actual : Fin n → Ty) : Prop :=
  ∀ k ∈ captured, actual k = ambient k

inductive Scope (n : Nat) where
  | captured : SymbolicCenter.Ref n → Scope n
  | quantified : SymbolicCenter.Ref n → Scope n

def select (captured : Frame n) (ref : SymbolicCenter.Ref n) : Scope n :=
  if ref.center ∈ captured then .captured ref else .quantified ref

def Scope.reference : Scope n → SymbolicCenter.Ref n
  | .captured r | .quantified r => r

def Scope.ty (pick : Scope n) (ambient : Fin n → Ty) (instanceTy : Ty) : Ty :=
  match pick with
  | .captured r => ambient r.center
  | .quantified _ => instanceTy

def Scope.numeric (pick : Scope n) (ambient : Fin n → Ty) (instanceTy : Ty) : Computation :=
  FixedSend.minimum pick.reference.declaration (pick.ty ambient instanceTy)

def replace (ambient : Fin n → Ty) (active : Fin n) (proposed : Ty) (k : Fin n) : Ty :=
  if k = active then proposed else ambient k

theorem select_ref (captured : Frame n) (ref : SymbolicCenter.Ref n) :
    (select captured ref).reference = ref := by
  unfold select
  split <;> rfl

theorem capture_unchanged (captured : Frame n) (ambient actual : Fin n → Ty)
    (e : Extends captured ambient actual) (ref : SymbolicCenter.Ref n) (h : ref.center ∈ captured) :
    actual ref.center = (select captured ref).ty ambient (actual ref.center) := by
  simp only [select,ite_eq_left h,Scope.ty]
  exact e _ h

theorem preserves_outside (captured : Frame n) (ambient : Fin n → Ty) (k : Fin n)
    (fresh : k ∉ captured) (A : Ty) : Extends captured ambient (replace ambient k A) := by
  intro other mem
  have ne : other ≠ k := by intro eq; subst other; exact fresh mem
  simp [replace,ne]

theorem representatives_exact (captured : Frame n) (ambient : Fin n → Ty) (ref : SymbolicCenter.Ref n)
    (T : Ty) :
      (∃ v, Extends captured ambient v ∧ v ref.center = T) ↔
      (∃ B, (select captured ref).ty ambient B = T) := by
  constructor
  · rintro ⟨v,e,same⟩
    by_cases h : ref.center ∈ captured
    · exact ⟨T,by simpa only [select,ite_eq_left h,Scope.ty] using (e _ h).symm.trans same⟩
    · exact ⟨T,by simp [select,h,Scope.ty]⟩
  · rintro ⟨B,haveB⟩
    by_cases h : ref.center ∈ captured
    · exact ⟨ambient,fun _ _ => rfl,by simpa only [select,ite_eq_left h,Scope.ty] using haveB⟩
    · refine ⟨replace ambient ref.center B,preserves_outside captured ambient ref.center h B,?_⟩
      simpa [replace,select,h,Scope.ty] using haveB

theorem substitutions_independent (captured : Frame n) (ambient : Fin n → Ty) (ref : SymbolicCenter.Ref n) (fresh : ref.center ∉ captured)
    (A B : Ty) :
    ∃ u v, Extends captured ambient u ∧ Extends captured ambient v ∧ u ref.center = A ∧ v ref.center = B := by
  exact ⟨replace ambient ref.center A,replace ambient ref.center B,
    preserves_outside captured ambient _ fresh _,
    preserves_outside captured ambient _ fresh _,
    by simp [replace],by simp [replace]⟩

theorem captured_equal_in_two_uses (captured : Frame n) (ambient u v : Fin n → Ty)
    (hu : Extends captured ambient u) (hv : Extends captured ambient v)
    (ref : SymbolicCenter.Ref n) (bound : ref.center ∈ captured) :
    u ref.center = v ref.center := (hu _ bound).trans (hv _ bound).symm

def principalFor (captured : Frame n) (p : OuterSymbolic.Export n) : Scope n :=
  select captured p.evidence.active

theorem models_of_captured_scheme (i : SymbolicEntry.Input n) (p : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := s) (.family i) = .symbolic p)
    (captured : Frame n) (ambient : Fin n → Ty) (out : Computation) :
    (∃ v, Extends captured ambient v ∧ SymbolicTyping.TypingAt i v out) ↔
    ∃ B, Comp.le Common.model ((principalFor captured p).numeric ambient B) out := by
  have q := (OuterSymbolic.return_exact i p).mp ret
  have exact_v (v : Fin n → Ty) :
      SymbolicTyping.TypingAt i v out ↔ Comp.le Common.model
      (FixedSend.minimum p.evidence.active.declaration (v p.evidence.active.center)) out :=
    SymbolicTyping.exact_when_aligned i p.evidence ((SymbolicEntry.returned_exact _ _).mp q.1) v out
  have ref := select_ref captured p.evidence.active
  constructor
  · rintro ⟨v,extendsValue,ht⟩
    obtain ⟨B,exactB⟩ := (representatives_exact captured ambient p.evidence.active _).mp ⟨v,extendsValue,rfl⟩
    refine ⟨B,?_⟩
    unfold principalFor Scope.numeric
    rw [ref,exactB]
    exact (exact_v v).mp ht
  · rintro ⟨B,above⟩
    let X := (principalFor captured p).ty ambient B
    obtain ⟨v,extendsValue,ex⟩ := (representatives_exact captured ambient p.evidence.active X).mpr ⟨B,rfl⟩
    refine ⟨v,extendsValue,(exact_v v).mpr ?_⟩
    rw [ex]
    unfold principalFor Scope.numeric at above
    rw [ref] at above
    exact above

end Yulang.I143.C689.FamilyFrame
