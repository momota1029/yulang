import Yulang.I143OptionalParser684

namespace Yulang.I143.C684.OptionalResume
open C683

def decode : EndpointRewrite.Decoder := fun t =>
  (OptionalParser.parse t).map fun p => ⟨EndpointDecoder.Piece.ofTag p.val,p.property⟩
def entry : Pipeline.Entry := EndpointPipeline.extendEntry SplitResume.entry decode
abbrev run {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @EndpointPipeline.check s SplitResume.entry decode
abbrev readback {s : Nat} := @EndpointPipeline.readback s SplitResume.entry decode

end Yulang.I143.C684.OptionalResume
