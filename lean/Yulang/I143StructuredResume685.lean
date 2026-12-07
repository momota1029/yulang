import Yulang.I143StructuredFallback685

namespace Yulang.I143.C685.StructuredResume

def entry : C683.Pipeline.Entry :=
  C684.UpperResume.extendEntry SelfResume.entry StructuredFallback.upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @C684.UpperResume.check s SelfResume.entry StructuredFallback.upper
abbrev readback {s : Nat} := @C684.UpperResume.readback s SelfResume.entry StructuredFallback.upper

end Yulang.I143.C685.StructuredResume
