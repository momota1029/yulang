import Yulang.I143LayeredResume683
import Yulang.I143WidthPiece683

namespace Yulang.I143.C683.WidthResume

def entry : Pipeline.Entry := Pipeline.extendEntry LayeredResume.entry WidthPiece.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s LayeredResume.entry WidthPiece.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s LayeredResume.entry WidthPiece.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.WidthResume
