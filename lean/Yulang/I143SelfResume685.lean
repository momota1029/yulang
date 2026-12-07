import Yulang.I143SelfPiece685

namespace Yulang.I143.C685.SelfResume

def entry : C683.Pipeline.Entry :=
  C684.UpperResume.extendEntry UsedFallbackResume.entry SelfPiece.upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @C684.UpperResume.check s UsedFallbackResume.entry SelfPiece.upper
abbrev readback {s : Nat} := @C684.UpperResume.readback s UsedFallbackResume.entry SelfPiece.upper

end Yulang.I143.C685.SelfResume
