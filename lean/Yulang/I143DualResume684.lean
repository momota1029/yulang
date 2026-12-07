import Yulang.I143DualParser684

namespace Yulang.I143.C684.DualResume
def entry : C683.Pipeline.Entry := UpperResume.extendEntry UpperResume.entry DualParser.parseUpper
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s UpperResume.entry DualParser.parseUpper
abbrev readback {s : Nat} := @UpperResume.readback s UpperResume.entry DualParser.parseUpper
end Yulang.I143.C684.DualResume
