import Yulang.I143LazyParser684

namespace Yulang.I143.C684.LazyResume
def entry : C683.Pipeline.Entry := UpperResume.extendEntry DualResume.entry LazyParser.parseUpper
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s DualResume.entry LazyParser.parseUpper
abbrev readback {s : Nat} := @UpperResume.readback s DualResume.entry LazyParser.parseUpper
end Yulang.I143.C684.LazyResume
