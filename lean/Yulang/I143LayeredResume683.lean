import Yulang.I143SpineResume683
import Yulang.I143LayeredOpen683

namespace Yulang.I143.C683.LayeredResume

def entry : Pipeline.Entry := Pipeline.extendEntry SpineResume.entry LayeredOpen.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s SpineResume.entry LayeredOpen.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s SpineResume.entry LayeredOpen.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.LayeredResume
