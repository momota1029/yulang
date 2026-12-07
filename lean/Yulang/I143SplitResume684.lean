import Yulang.I143SplitParser684

namespace Yulang.I143.C684.SplitResume
open C683

def decode : EndpointRewrite.Decoder := fun t =>
  (SplitParser.parse t).map fun p => ⟨EndpointDecoder.Piece.ofTag p.val,p.property⟩
def entry : Pipeline.Entry := EndpointPipeline.extendEntry RepairResume.entry decode
abbrev run {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @EndpointPipeline.check s RepairResume.entry decode
abbrev readback {s : Nat} := @EndpointPipeline.readback s RepairResume.entry decode

end Yulang.I143.C684.SplitResume
