import Yulang.I143MixedParser684

namespace Yulang.I143.C684.MixedResume
def entry : C683.Pipeline.Entry := UpperResume.extendEntry LazyResume.entry MixedParser.parseUpper
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s LazyResume.entry MixedParser.parseUpper
abbrev readback {s : Nat} := @UpperResume.readback s LazyResume.entry MixedParser.parseUpper
end Yulang.I143.C684.MixedResume
