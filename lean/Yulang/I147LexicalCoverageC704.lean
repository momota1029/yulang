import Yulang.I147FrozenStatementsC704

/-! Coverage of every independent source decoder that represents
lexical uses. The fixed propositions and entry are not modified. -/
namespace Yulang.I147.C704
open Yulang.I142.C677 (Input)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared (checked)
open Yulang.I146.C703
open Source

theorem option_map_keeps_an_actual_result {a : Option α} (f : α → β) (some : a.isSome = true) :
    (a.map f).isSome = true := by
  obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp some
  rfl

theorem thunk_ready_is_total_on_its_actual_source_word (i : Input 1)
    (w : {bs : List Bool // bs ≠ [] ∧ i = Yulang.I143.C689.CapturedBatch.input bs}) :
    (ThunkScope.read i w).isSome = true := by
  obtain ⟨r,found,_⟩ := ThunkScope.the_independent_word_certificate_has_a_real_public_scheme i w
  unfold ThunkScope.read
  split
  · rename_i no
    rw [no] at found
    contradiction
  · rfl

theorem empty_context_value_let_readback_is_total (i : Input 1)
    (p : {t : Yulang.I146.C702.Records.UseModel.Tree // i = valueInput t}) :
    (readyValueLet (n := n) i p).isSome = true := by
  obtain ⟨t,rfl⟩ := p
  obtain ⟨r,pass⟩ := finite_pure_value_let_readback_checks (n := n) t
  unfold readyValueLet
  dsimp only
  split
  · rename_i absent
    rw [absent] at pass
    contradiction
  · rfl

theorem checked_lexical_gate_guarantees_actual_publication (i : Input s)
    (surface : lexicalScope i = true) :
    (checkedLexical (n := n) i).isSome = true := by
  cases s with
  | zero => cases surface
  | succ rest =>
    cases rest with
    | succ rest => cases surface
    | zero =>
      have inSyntax : ((ThunkScope.readInput i).isSome || (decodeValueLet i).isSome) = true := surface
      cases head : ThunkScope.readInput i with
      | some w =>
        simp only [checkedLexical,head]
        exact option_map_keeps_an_actual_result _ (thunk_ready_is_total_on_its_actual_source_word i w)
      | none =>
        have valid : (decodeValueLet i).isSome = true := by simpa [head] using inSyntax
        obtain ⟨w,look⟩ := Option.isSome_iff_exists.mp valid
        simp only [checkedLexical,head,look,Option.bind_some]
        exact option_map_keeps_an_actual_result _ (empty_context_value_let_readback_is_total i w)

theorem any_selected_symbolic_source_has_a_real_published_choice
    (i : Yulang.I143.C689.SymbolicEntry.Input n) (guard : selectable (Program.family (s := s) i) = true) :
    (checkedChoice (Program.family (s := s) i)).isSome = true := by
  change (ResumePilot.admittedScope (Program.family (s := s) i) || familyScope i) = true at guard
  by_cases prior : ResumePilot.admittedScope (Program.family (s := s) i) = true
  · simp only [checkedChoice,prior,dite_true]
    exact option_map_keeps_an_actual_result _ (priorRead_total _ prior)
  · have decoded := (Bool.or_eq_true_iff.mp guard).resolve_left prior
    obtain ⟨p,ran⟩ := Option.isSome_iff_exists.mp decoded
    simp only [checkedChoice,prior,ran,Option.bind_some]
    exact option_map_keeps_an_actual_result _ (a_source_family_plan_always_gets_checked (s := s) i p)

end Yulang.I147.C704
