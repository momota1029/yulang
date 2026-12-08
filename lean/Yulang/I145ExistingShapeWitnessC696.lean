import Yulang.I145ReadbackGapC696

namespace Yulang.I145.C696.Readback
open Yulang.I144
open C690.Interface (Typed)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp CompTerm TyTerm)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C689
open C692.NestedInhabitation (closedArg handled send_at_center)

namespace RecordGap
open C693.Structural.RecordGap (program raw saved nestedRhs result call_typed rhs_typed)
open C692.PolyControls (tbl sendAST)

/-- Already-existing term grammar, with a symbolic value slot for the
family center (false) and a row slot for the known operation (true).
This is a typed witness, not a universal result-covering scheme. -/
def witnessCode : CompTerm Bool :=
  ⟨.arrow (.var false) .empty
    (.pair (.pair (.record 17 (.base .int) .exactEmpty)
      (.record 17 (.base .bool) .exactEmpty)) (.var false))
    (.join (.join .empty .empty) (.var true)),.empty⟩

def slots (v : Fin 1 → Common.Ty) : Bool → Computation
  | false => closedArg v
  | true => handled v

theorem normal_type_is_typed (v : Fin 1 → Common.Ty) :
    Typed program v (witnessCode.eval Common.model (slots v)) := by
  let S := SymbolicTyping.semantics tbl v
  let a := closedArg v
  let Γ : List (Binding 1) := [.mono a]
  have f := C690.CaptureTransport.closed_weakening (send_at_center v) (saved Γ)
  have argument : Typing S (saved Γ) (.var 2) a := .var rfl (.mono (comp_refl _))
  have side : Typing S (saved Γ) (.app sendAST.embed (.var 2)) (handled v) :=
    .app f argument ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  have both := Typing.pair (call_typed S Γ .int) (call_typed S Γ .bool) (comp_refl _)
  have core := Typing.pair both side (comp_refl _)
  have second := Typing.letValue rfl (rhs_typed S Γ a) core
  exact .lam (a := a) (.letValue rfl (C691.RemainingBoundary.identity_at a) second) (comp_refl _)

theorem not_that_legacy_grammar (v : Fin 1 → Common.Ty)
    (sig : Yulang.I143.C689.OuterSymbolic.Signature 1)
    (all : v = boolCenter) :
    witnessCode.eval Common.model (slots v) ≠ (sig.interpret v).numeric := by
  subst v
  intro eq
  exact captured_record_not_legacy_signature sig (eq ▸ normal_type_is_typed boolCenter)

end RecordGap
end Yulang.I145.C696.Readback
