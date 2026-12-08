import Yulang.I144FamilyCoverageC693

namespace Yulang.I144.C693.GenericFamily
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open C691 (Scheme)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)

abbrev Root (i : SymbolicEntry.Input n) :=
  Packet (fromFamily i.table) Unit (decode ([] : List (Slot (fromFamily i.table) 1 Unit))) i.ast.embed

theorem root_model (i : SymbolicEntry.Input n) (p : Root i) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ w, p.check v () w ∧ Core.PresenceGeneration.Comp.le Common.model (p.read v () w) out := by
  have model := p.exact v () out
  change CommonEffectRecursiveSource.Typing (semantics (fromFamily i.table) v) [] i.ast.embed out ↔ _ at model
  rw [from_family_semantics] at model
  exact model

def scheme (i : SymbolicEntry.Input n) (p : Root i) : Scheme (Program.family (s := s) i) where
  Params v := {w : p.Param // p.check v () w}
  instantiate v choice := p.read v () choice.val
  sound v choice := (root_model (s := s) i p v _).mpr ⟨choice.val,choice.property,comp_refl _⟩

theorem plan_exact (i : SymbolicEntry.Input n) (p : Root i) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (scheme (s := s) i p).Up v out :=
  (root_model (s := s) i p v out).trans ⟨fun ⟨w,h,le⟩ => ⟨⟨w,h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.val,w.property,le⟩⟩

inductive View : Program s n → Type 1 where
  | old {i : Program s n} : Structural.View i → View i
  | guarded (i : SymbolicEntry.Input n) : Root i → View (Program.family i)

def family (i : SymbolicEntry.Input n) : View (Program.family (s := s) i) :=
  if test (Program.family (s := s) i) then
    match compile ([] : List (Slot (fromFamily i.table) 1 Unit)) i.ast with
    | some p => .guarded i p
    | none => .old (Structural.candidate (Program.family i))
  else .old (Structural.candidate (Program.family i))

def run (i : Program s n) : View i :=
  match i with
  | .ground g => .old (Structural.candidate (.ground g))
  | .family x => family x

def View.plans : {i : Program s n} → View i → List (Scheme i)
  | _,.old v => v.answers
  | _,.guarded i p => [scheme i p]

def View.rejects : {i : Program s n} → View i → Bool
  | _,.old v => v.rejects
  | _,.guarded _ _ => false

theorem actual_family_plan (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i)) :
    ∃ p : Root i, run (Program.family (s := s) i) = .guarded i p := by
  change test (Program.family (s := s) i) = true at inside
  have localShape : C690.Fragment.expr i.table.length [] false i.ast = true :=
    (Bool.and_eq_true_iff.mp inside).1
  obtain ⟨p,compiled⟩ := covers i.ast ([] : List (Slot (fromFamily i.table) 1 Unit)) [] false rfl (by rw [from_family_length]; exact localShape)
    (zeroHandlers_of_table (fromFamily i.table) i.ast (from_family_locals i.table))
  exact ⟨p,by simp [run,family,inside,compiled]⟩

theorem actual_all_family_principal (i : SymbolicEntry.Input n)
    (inside : F (Program.family (s := s) i)) :
    ∃ a ∈ (run (Program.family (s := s) i)).plans, ∀ v out,
      Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  obtain ⟨p,actual⟩ := actual_family_plan i inside
  rw [actual]
  exact ⟨_,List.mem_singleton_self _,plan_exact i p⟩

theorem actual_all_family_exact (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (run (Program.family (s := s) i)).plans, a.Up v out := by
  obtain ⟨p,actual⟩ := actual_family_plan i inside
  rw [actual]
  change _ ↔ ∃ a ∈ [scheme (s := s) i p], a.Up v out
  simpa only [List.mem_singleton,exists_eq_left] using plan_exact (s := s) i p v out

theorem rejected_safe (i : Program s n) (view : View i) (reject : view.rejects = true) :
    ∀ v out, ¬ Typed i v out := by
  cases view with
  | guarded => contradiction
  | old v => cases v with
    | indexed => contradiction
    | prior old => exact Yulang.I144.C692.SavedPreview.reject_sound i old reject

theorem actual_rejected_safe (i : Program s n) (h : (run i).rejects = true) :
    ∀ v out, ¬ Typed i v out := rejected_safe i _ h

theorem keeps_off_family (i : SymbolicEntry.Input n) (off : test (Program.family (s := s) i) = false) :
    run (Program.family (s := s) i) = .old (Structural.candidate (Program.family (s := s) i)) := by
  simp [run,family,off]

end Yulang.I144.C693.GenericFamily
