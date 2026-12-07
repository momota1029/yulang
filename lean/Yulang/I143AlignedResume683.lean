import Yulang.I143WidthResume683
import Yulang.I143AlignedParser683

namespace Yulang.I143.C683.AlignedResume

def entry : Pipeline.Entry := Pipeline.extendEntry WidthResume.entry AlignedParser.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s WidthResume.entry AlignedParser.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s WidthResume.entry AlignedParser.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.AlignedResume
