import Yulang.I146CompoundRootBoundaryC701

/-! Register the positive-argument proof behind an independent syntax
certificate. This internal layer is not a candidate chosen from a
successful solver answer or an exterior definition. -/
namespace Yulang.I146.C701.Covariant.Data

open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Scheme Valuation)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Covariant
open Yulang.I146.C701.Send (richerFamilySlices)

def parseArgument : (t : Resolved s) → Option {p : Shape // p.ast = t}
  | .var 0 => some ⟨.root,rfl⟩
  | .lit b => some ⟨.literal b,rfl⟩
  | .pair l r => do
    let a ← parseArgument l
    let b ← parseArgument r
    return ⟨.pair a.val b.val,by rw [Shape.ast,a.property,b.property]⟩
  | .variant k t => do
    let a ← parseArgument t
    return ⟨.variant k a.val,by rw [Shape.ast,a.property]⟩
  | _ => none

theorem parse_argument_covers (a : Shape) : (parseArgument (a.ast (s := s))).isSome = true := by
  induction a with
  | root | literal _ => rfl
  | pair l r il ir =>
    obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp il
    obtain ⟨b,look⟩ := Option.isSome_iff_exists.mp ir
    simp [Shape.ast,parseArgument,bind,Option.pure_def,found,look]
  | variant k a ih =>
    obtain ⟨b,look⟩ := Option.isSome_iff_exists.mp ih
    simp [Shape.ast,parseArgument,bind,Option.pure_def,look]

def source (i : Input s) : Bool :=
  match i with
  | ⟨[],[],.lam (.app (.var 0) a)⟩ => (parseArgument a).isSome
  | _ => false

theorem source_iff_positive_syntax (i : Input s) :
    source i = true ↔ ∃ a : Shape, i = a.input := by
  constructor
  · intro covered
    obtain ⟨ds,context,body⟩ := i
    cases ds with
    | cons _ _ => cases covered
    | nil =>
      cases context with
      | cons _ _ => cases covered
      | nil =>
        cases body with
        | lam b =>
          cases b with
          | app f x =>
            cases f with
            | var j =>
              cases j with
              | zero =>
                obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp
                  (show (parseArgument x).isSome = true from covered)
                exact ⟨a.val,by rw [Shape.input,a.property]⟩
              | succ j => cases covered
            | _ => cases covered
          | _ => cases covered
        | _ => cases covered
  · rintro ⟨a,rfl⟩
    exact parse_argument_covers a

theorem actual_positive_fragment (i : Input s) (inSyntax : source i = true) :
    ∃ r : Readback (Port n), positiveReadback i = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨a,rfl⟩ := (source_iff_positive_syntax i).mp inSyntax
  exact positive_call_trial_checked_exact a

def covered : Program s n → Bool
  | .ground i => source i
  | .family _ => false

def coveredScheme : ∀ {s n} (i : Program s n), covered i = true → Scheme i
  | _,_,.family _,fail => False.elim (by cases fail)
  | _,_,.ground i,inSyntax =>
    match known : positiveReadback i with
    | some r => groundScheme i r (by
        obtain ⟨q,got,models⟩ := actual_positive_fragment i inSyntax
        have same := Option.some.inj (got.symm.trans known)
        subst q
        exact models)
    | none => False.elim (by
        obtain ⟨_,got,_⟩ := actual_positive_fragment i inSyntax
        rw [known] at got
        cases got)

theorem covered_scheme_exact (i : Program s n) (h : covered i = true) (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (coveredScheme i h).Up v out := by
  cases i with
  | family i => cases h
  | ground i =>
    obtain ⟨r,got,exactModels⟩ := actual_positive_fragment (n := n) i h
    simp only [coveredScheme]
    split
    · rename_i q chosen
      have equal := Option.some.inj (chosen.symm.trans got)
      subst q
      exact exactModels out
    · rename_i missing
      rw [missing] at got
      cases got

def positiveLayer : Layer := ⟨covered,coveredScheme,covered_scheme_exact⟩

def checkedSubfragments : Layer := combine richerFamilySlices positiveLayer

theorem checked_trial_consumes_original_compound_packet (i : Input s) (h : source i = true) :
    let j : Program s n := .ground i
    ∃ a : Scheme j, advance checkedSubfragments j (prepare j) = .returned [a] ∧
      ∀ out, (original j).Holds () out ↔ a.Up () out := by
  let j : Program s n := .ground i
  have accepted : checkedSubfragments.test j = true := by
    change (richerFamilySlices.test j || covered j) = true
    have incl : covered j = true := h
    simp only [incl,Bool.or_true]
  have got := task_support_makes_single_checked_result checkedSubfragments j (prepare j)
    (original j) rfl accepted
  exact ⟨checkedSubfragments.scheme j accepted,got.1,got.2 ()⟩

theorem out_of_scope_capture_is_not_rejected_in_combined_layer :
    let p : Program 1 1 := .ground negativeCapture
    advance checkedSubfragments p (prepare p) = prepare p ∧ (original p).Holds () witness := by
  dsimp only
  let p : Program 1 1 := .ground negativeCapture
  have fit := (Yulang.I144.C690.Rejection.deferred_models (original p) () _).mpr negative_capture_has_a_declared_result
  exact ⟨(keeping_actual_unhandled_models checkedSubfragments p (prepare p) (original p) rfl rfl () _ fit).1,fit⟩

end Yulang.I146.C701.Covariant.Data
