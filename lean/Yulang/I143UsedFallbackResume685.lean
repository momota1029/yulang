import Yulang.I143ProbeContext685

namespace Yulang.I143.C685.UsedFallbackResume

def entry : C683.Pipeline.Entry :=
  C684.UpperResume.extendEntry StrongResume.entry ProbeContext.fallbackUpper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @C684.UpperResume.check s StrongResume.entry ProbeContext.fallbackUpper
abbrev readback {s : Nat} := @C684.UpperResume.readback s StrongResume.entry ProbeContext.fallbackUpper

end Yulang.I143.C685.UsedFallbackResume
