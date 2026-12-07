import Yulang.I143DirectionalPiece684

namespace Yulang.I143.C684.DirectionalResume
def entry : C683.Pipeline.Entry := UpperResume.extendEntry OpenResume.entry DirectionalPiece.parseUpper
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s OpenResume.entry DirectionalPiece.parseUpper
abbrev readback {s : Nat} := @UpperResume.readback s OpenResume.entry DirectionalPiece.parseUpper
end Yulang.I143.C684.DirectionalResume
