import Yulang.I143LatticeResume683
import Yulang.I143CompatibleParser683

namespace Yulang.I143.C683.CompatibleResume

def entry : Pipeline.Entry := Pipeline.extendEntry LatticeResume.entry CompatibleParser.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s LatticeResume.entry CompatibleParser.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s LatticeResume.entry CompatibleParser.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.CompatibleResume
