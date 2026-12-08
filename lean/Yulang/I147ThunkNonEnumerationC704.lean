import Yulang.I147LexicalNonEnumerationC704

/-! The required both example is one of arbitrarily many accepted
authored client sequences in the two fixed declared Unit operations.
The entire received sequence, not just its length or count, is checked. -/
namespace Yulang.I147.C704.ThunkScope

open Yulang.I143.C689.CapturedBatch
open Yulang.I143.C687.CapturedBoth (runAST useAST declaration flip other)
open Yulang.I144.C690.Fragment (Program Binder expr)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.Rejection (deferred_models)
open Common (rowEmpty)

theorem every_authored_thunk_word_is_structurally_scoped (w : List Bool) :
    expr 2 [.ordinary,.ordinary] false (tuple w) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have use : expr 2 [.ordinary,.ordinary] false (useAST (index x)) = true := by cases x <;> rfl
    simpa only [tuple,expr,use,Bool.true_and] using ih

theorem every_nonempty_authored_thunk_word_enters_the_fixed_fragment (b : Bool) (bs : List Bool) :
    Fixed.FPrime (Program.ground (n := n) (input (b::bs))) := by
  have syntaxScope : Yulang.I144.C690.Fragment.ground (input (b::bs)) = true := by
    change expr 2 [.ordinary,.ordinary] false (tuple (b::bs)) = true
    exact every_authored_thunk_word_is_structurally_scoped _
  have decodes := reading_any_nonempty_protocol_preserves_its_whole_source b bs
  have lexical : lexicalScope (input (b::bs)) = true := by simp only [lexicalScope,decodes,Bool.true_or]
  change (Yulang.I144.C690.Fragment.ground (input (b::bs)) &&
    (Yulang.I146.C703.ResumePilot.admittedScope (Program.ground (n := n) (input (b::bs))) ||
      scalarPublicScope (input (b::bs)) || lexicalScope (input (b::bs)))) = true
  rw [syntaxScope,lexical]
  cases (Yulang.I146.C703.ResumePilot.admittedScope (Program.ground (n := n) (input (b::bs))) ||
    scalarPublicScope (input (b::bs))) <;> rfl

theorem finite_thunk_protocol_really_returns_one_scheme_for_all_captures_and_results
    (b : Bool) (bs : List Bool) :
    let p := Program.ground (n := n) (input (b::bs))
    ∃ a, Fixed.run p = .returned [a] ∧
      (∀ cap, a.Up () (witnessed cap (b::bs))) ∧ ∀ out, Typed p () out ↔ a.Up () out := by
  let p := Program.ground (n := n) (input (b::bs))
  have live : Typed p () (witnessed rowEmpty (b::bs)) := all_uses rowEmpty _
  obtain ⟨a,_,actual,equiv⟩ := Fixed.inside_live_source_consumes_the_actual_packet_with_all_models
    p (every_nonempty_authored_thunk_word_enters_the_fixed_fragment b bs) ⟨(),_,live⟩
  have transfer (out) := (deferred_models (Yulang.I144.C690.EntryPoint.original p) () out).symm.trans (equiv () out)
  exact ⟨a,actual,fun cap => (transfer _).mp (all_uses cap _),transfer⟩

end Yulang.I147.C704.ThunkScope
