import Yulang.I143AlignedResume683
import Yulang.I143LayoutParser683

namespace Yulang.I143.C683.LayoutResume

def entry : Pipeline.Entry := Pipeline.extendEntry AlignedResume.entry LayoutParser.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s AlignedResume.entry LayoutParser.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s AlignedResume.entry LayoutParser.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.LayoutResume
