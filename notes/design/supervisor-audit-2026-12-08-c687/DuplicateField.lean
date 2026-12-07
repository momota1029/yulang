import Yulang.I143VariantDecoder687

/-! Audit the first-field-wins mutation through the sealed resume entries. -/
namespace Yulang.SupervisorAuditC687.DuplicateField

open I142.C677 (Input)
open I143.C687
open CommonEffectRequestGeneration (Declaration)

private def operation (key : Nat) : Declaration Empty :=
  ⟨0, key, [], .base .unit, .base .bool⟩

/-- The C676 duplicate-label fixture under a pure Boolean consumer, in the C677 input format. -/
def input : Input 1 :=
  ⟨[operation 89, operation 97],
   [⟨.arrow (.base .bool) .empty (.base .bool) .empty, []⟩],
   .app (.var 0) (.field 7 (.record 7 (.lit .int) (.record 7 (.lit .bool) .emptyRecord)))⟩

/-- Evaluate the final coverage test and executable outcome for the same fixture. -/
def run : IO Unit := do
  IO.println s!"covered\t{VariantPathResume.covered input}"
  match VariantPathResume.final input with
  | .malformedDeclarations => IO.println "outcome\tmalformedDeclarations"
  | .deferred _ => IO.println "outcome\tdeferred"
  | .inferred alternatives => IO.println s!"outcome\tinferred {alternatives.length}"
  | .rejected => IO.println "outcome\trejected"

end Yulang.SupervisorAuditC687.DuplicateField

/-- Run the duplicate-field probe as a native executable. -/
def main : IO Unit := Yulang.SupervisorAuditC687.DuplicateField.run
