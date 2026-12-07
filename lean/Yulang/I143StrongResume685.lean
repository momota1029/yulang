import Yulang.I143Coeffective685

namespace Yulang.I143.C685.StrongResume

def entry : C683.Pipeline.Entry :=
  C684.UpperResume.extendEntry MeetResume.entry Coeffective.upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @C684.UpperResume.check s MeetResume.entry Coeffective.upper
abbrev readback {s : Nat} := @C684.UpperResume.readback s MeetResume.entry Coeffective.upper

end Yulang.I143.C685.StrongResume
