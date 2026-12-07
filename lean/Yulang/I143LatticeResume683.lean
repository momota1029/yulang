import Yulang.I143LayoutResume683
import Yulang.I143LatticeParser683

namespace Yulang.I143.C683.LatticeResume

def entry : Pipeline.Entry := Pipeline.extendEntry LayoutResume.entry LatticeParser.parse
abbrev resume {s : Nat} := @Pipeline.Entry.base entry s
abbrev check {s : Nat} := @Pipeline.check s LayoutResume.entry LatticeParser.parse
abbrev sound {s : Nat} := @Pipeline.Entry.sound entry s
abbrev pending_exact {s : Nat} := @Pipeline.Entry.pending entry s
abbrev readback {s : Nat} := @Pipeline.readback s LayoutResume.entry LatticeParser.parse
abbrev rejected_sound {s : Nat} := @Pipeline.Entry.reject entry s

end Yulang.I143.C683.LatticeResume
