import Yulang.I143UniversalParser684

namespace Yulang.I143.C684.UniversalResume
open C683

def decode : EndpointRewrite.Decoder := fun t =>
  (UniversalParser.parse t).map fun p => ⟨p.val.exact,p.property⟩
def entry : Pipeline.Entry := EndpointPipeline.extendEntry OptionalResume.entry decode
abbrev run {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @EndpointPipeline.check s OptionalResume.entry decode
abbrev readback {s : Nat} := @EndpointPipeline.readback s OptionalResume.entry decode

end Yulang.I143.C684.UniversalResume
