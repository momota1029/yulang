import Yulang.I143RepairParser683
import Yulang.I143EndpointPipeline683
import Yulang.I143EndpointRewrite683

/-! Typechecked adapter from a real previous entrance. Verification covers
both substantiated alternatives and every preserved deferred model. -/
namespace Yulang.I143.C683.RepairResume

def entry : Pipeline.Entry :=
  EndpointPipeline.extendEntry EndpointPipeline.entry
    (fun t => (RepairParser.parse t).map fun p => ⟨EndpointDecoder.Piece.ofTag p.val,p.property⟩)
abbrev run {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @EndpointPipeline.check s EndpointPipeline.entry
  (fun t => (RepairParser.parse t).map fun p => ⟨EndpointDecoder.Piece.ofTag p.val,p.property⟩)
abbrev readback {s : Nat} := @EndpointPipeline.readback s EndpointPipeline.entry
  (fun t => (RepairParser.parse t).map fun p => ⟨EndpointDecoder.Piece.ofTag p.val,p.property⟩)
end Yulang.I143.C683.RepairResume
