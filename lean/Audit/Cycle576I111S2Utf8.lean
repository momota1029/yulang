import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditUtf8576

private def call : Call := ⟨"result","show",⟨114,133⟩,⟨⟨115,124⟩,.variant "Atom" "one"⟩⟩

/-- An actual independent source outside the four earlier fixtures, with
no recursion and two multibyte characters before the literal call. -/
private def file : File :=
  ⟨"enum Atom = one\n\nrole Show 'a:\n    our x.show: () -> str\nimpl Show Atom:\n    our x.show u = \"束⛄\"\n\nmy result = [Atom::one].show ()\n",[
    ⟨⟨0,15⟩,.enum "Atom" "one"⟩,
    ⟨⟨17,56⟩,.role "Show" "a" "x" "show" ⟨35,56⟩⟩,
    ⟨⟨57,100⟩,.implementation
      ⟨"Show",.named "Atom",none,"show","x","u",⟨⟨92,100⟩,"束⛄"⟩⟩⟩,
    ⟨⟨102,133⟩,.invocation call⟩]⟩

private def charIndexedCall : Call :=
  ⟨"result","show",⟨110,129⟩,⟨⟨111,120⟩,.variant "Atom" "one"⟩⟩

private def charIndexedFile : File :=
  ⟨file.text,file.statements.take 3 ++ [⟨⟨98,129⟩,.invocation charIndexedCall⟩]⟩

theorem utf8_original_has_scope_and_actual_call :
    SyntaxScope file ∧ CallAt file 3 call :=
  ⟨by decide +kernel,rfl⟩

/-- The character-position counterexample is outside the original
grammar scope. No claim is made about lowering arbitrary forged tapes. -/
theorem replacing_byte_addresses_by_character_positions_breaks_scope :
    ¬ SyntaxScope charIndexedFile := by
  decide +kernel

private def observe (p : TypedPrefix) :=
  (p.call.unitSpan,p.recs.length,p.equations.length,p.intervals.length)

private def output := (Lower576.lower (Emit574.emittedTape file 3)).map observe

theorem exact_actual_runtime_without_recursive_declarations :
    output = some (⟨131,133⟩,0,2,0) := by
  have h := utf8_original_has_scope_and_actual_call
  unfold output
  rw [Coherence576.lower_exact_tape_read_formula (Emit574.executable_tape_has_every_original_field h.1 h.2)]
  decide +kernel

#eval output

#print axioms utf8_original_has_scope_and_actual_call
#print axioms replacing_byte_addresses_by_character_positions_breaks_scope
#print axioms exact_actual_runtime_without_recursive_declarations
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditUtf8576
