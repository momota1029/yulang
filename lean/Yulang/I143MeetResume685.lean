import Yulang.I143MeetContext685

namespace Yulang.I143.C685.MeetResume

def entry : C683.Pipeline.Entry :=
  C684.UpperResume.extendEntry C684.DirectionalResume.entry MeetContext.parse

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @C684.UpperResume.check s C684.DirectionalResume.entry MeetContext.parse
abbrev readback {s : Nat} := @C684.UpperResume.readback s C684.DirectionalResume.entry MeetContext.parse

end Yulang.I143.C685.MeetResume
