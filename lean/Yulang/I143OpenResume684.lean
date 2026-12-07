import Yulang.I143OpenParser684

namespace Yulang.I143.C684.OpenResume
def entry : C683.Pipeline.Entry := UpperResume.extendEntry MixedResume.entry OpenParser.parseUpper
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s MixedResume.entry OpenParser.parseUpper
abbrev readback {s : Nat} := @UpperResume.readback s MixedResume.entry OpenParser.parseUpper
end Yulang.I143.C684.OpenResume
