import Yulang.I144FiniteApplicationGateC690

/-! AST controls for the new general rules. These are test applications,
not extra recognizers or expansions of F. -/
namespace Yulang.I144.C690.LiveEvidence
open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (pure)

theorem actual_captured_let (cap : Common.Row) (uses : List Bool) (out : Computation) :
    Typing CapturedBoth.signatures (CapturedBoth.outerEnv cap)
        (Resolved.letE CapturedBoth.runAST (CapturedBatch.tuple uses)).embed out ↔
      Typing CapturedBoth.signatures (CapturedBoth.capturedEnv cap) (CapturedBatch.tuple uses).embed out := by
  exact LetComposition.fixed_capture_value_let CapturedBoth.signatures
    (CapturedBoth.outerEnv cap) CapturedBoth.runAST.embed (CapturedBatch.tuple uses).embed rfl
    (LetComposition.lambda_purifies _ _ _) ⟨_,CapturedBoth.run_at cap Common.rowEmpty⟩ out

theorem captured_tuple_with_explicit_plan (cap : Common.Row) (uses : List Bool) :
    Typing CapturedBoth.signatures (CapturedBoth.outerEnv cap)
      (Resolved.letE CapturedBoth.runAST (CapturedBatch.tuple uses)).embed
      (pure (CapturedBatch.tupleTy cap uses)) :=
  (actual_captured_let cap uses _).mpr (CapturedBatch.tuple_typed cap uses)

def unitCode := FamilyComposition.compile Controls.send.table (.lit .unit)
def pairCode := FamilyComposition.compile Controls.send.table (.pair Controls.send.ast Controls.send.ast)
def nests : Resolved 1 := .variant 17 (.pair (.lit .unit)
  (.branch (.lit .bool) Controls.send.ast (.pair Controls.send.ast (.lit .int))))
def nestedCode := FamilyComposition.compile Controls.send.table nests

def status : Option ((p : SymbolicApplication.Packet table f x) × IndexedResumption.AtValuation p v) → String
  | none => "no packet"
  | some ⟨_,.pending⟩ => "pending"
  | some ⟨_,.checked _ _⟩ => "checked"
  | some ⟨_,.empty _⟩ => "empty here"

def pureUnionArgument : Resolved 1 := .branch (.lit .bool) (.lit .bool) (.lit .int)
def runAt (arg : Resolved 1) (types : List Inference.Base) : String :=
  status (FiniteApplication.run Controls.send.table Controls.send.ast arg (fun _ => BaseUnionCode.mask types))

end Yulang.I144.C690.LiveEvidence
