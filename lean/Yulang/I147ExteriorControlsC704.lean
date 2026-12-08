import Yulang.I147ExteriorResultsC704

/-! Actual required controls of the frozen entry. The lists here
observe source membership and outcomes; neither list is used by the
source decoder, the checker, or the entry. -/
namespace Yulang.I147.C704.Fixed.Controls

open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Outcome Typed)
open C690.EntryPoint (original)
open C690.Controls (both echo strip strip2 send one field branchPair)
open Yulang.I145.C696.Controls (badCallee recordChoice polyId)
open Yulang.I146.C698.Shared.Assembly (explicitStop)
open Yulang.I146.C701.Boundary (outwardCapture result source_outward_capture_is_typed)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def requiredEight : List (Program 1 1) :=
  [.ground both,.ground echo,.ground strip,.ground strip2,.family send,
   .family C693.Structural.RecordGap.raw,.family C692.PolyControls.escapingInput,.family explicitStop]

def additionalValues : List (Program 1 1) :=
  [.ground one,.ground field,.ground branchPair,.ground recordChoice,.ground polyId]

def acceptedAndReturned (p : Program 1 1) : Prop :=
  FPrime p ∧ ∃ a, run p = .returned [a]

theorem each_required_control_enters_from_source_and_really_returns_one_scheme :
    ∀ p ∈ requiredEight, acceptedAndReturned p := by
  intro p mem
  simp only [requiredEight,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl,_,rfl⟩

theorem each_data_and_value_let_control_really_returns_one_scheme :
    ∀ p ∈ additionalValues, acceptedAndReturned p := by
  intro p mem
  simp only [additionalValues,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,_,rfl⟩

theorem all_required_actual_schemes_match_the_independent_typing :
    ∀ p ∈ requiredEight ++ additionalValues,
      ∃ a, begin p = .deferred (original p) ∧ run p = .returned [a] ∧
        ∀ v out, (original p).Holds v out ↔ a.Up v out := by
  intro p mem
  obtain ⟨_,a,ran⟩ := (List.mem_append.mp mem).elim
    (each_required_control_enters_from_source_and_really_returns_one_scheme p)
    (each_data_and_value_let_control_really_returns_one_scheme p)
  have picked : a ∈ (run p).results := by rw [ran]; exact List.mem_singleton_self _
  exact ⟨a,rfl,ran,fun v out => (C690.Rejection.deferred_models _ v out).trans
    (every_actual_return_has_the_full_model_set p a picked v out)⟩

theorem literal_callee_is_refuted_without_adding_it_to_the_fragment :
    let p := Program.ground (n := 1) badCallee
    ¬ FPrime p ∧ (run p).isRejected = true ∧ ∀ out, ¬ Typed p () out := by
  let p := Program.ground (n := 1) badCallee
  refine ⟨?_,rfl,rejection_has_no_models_even_without_a_syntax_hypothesis p rfl ()⟩
  intro inside
  cases inside

theorem ordinary_typed_outward_application_stays_a_real_deferred_packet :
    let p := Program.ground (n := 1) outwardCapture
    ¬ FPrime p ∧ run p = .deferred (original p) ∧ (original p).Holds () result := by
  let p := Program.ground (n := 1) outwardCapture
  have typed := (C690.Rejection.deferred_models (original p) () _).mpr source_outward_capture_is_typed
  have outside : ¬ FPrime p := by intro h; cases h
  refine ⟨outside,?_,typed⟩
  exact valid_out_of_scope_is_the_exact_same_input_residual p (original p) outside () result typed

end Yulang.I147.C704.Fixed.Controls
