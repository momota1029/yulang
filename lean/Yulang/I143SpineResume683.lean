import Yulang.I143Pipeline683

namespace Yulang.I143.C683.SpineResume

def entry : Pipeline.Entry := Pipeline.extendEntry Pipeline.closed SpinePiece.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s Pipeline.closed SpinePiece.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s Pipeline.closed SpinePiece.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.SpineResume
