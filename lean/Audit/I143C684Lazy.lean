import Yulang.I143LazyResume684
import Audit.I143C684Dual

namespace Yulang.I143.C684.LazyAudit
open C682 C683 LayoutAudit LatticeAudit UniversalAudit DualAudit
open Yulang.I142.C677 (Declarative)

def ignored : Actual.Response := .recordDefault 1 different unstable
def needed : Actual.Response := .recordDefault 8 different unstable
def optionalOnly : Actual.Response := .recordDefault 1 maybeA unstable
def repeated : Actual.Response := .recordDefault 1 ignored unstable

#guard [ignored,repeated].all (fun p =>
  let i := actual p
  (DualResume.run i).residual.isSome && LazyResume.check i &&
  (LazyResume.run i).alternatives.length == 1 &&
    !(LazyResume.run i).residual.isSome)

#guard [needed,optionalOnly,unstable].all (fun p =>
  (LazyResume.run (actual p)).residual.isSome &&
  (LazyResume.run (actual p)).alternatives.isEmpty)

theorem needed_typed : Declarative (actual needed) (.top,Common.rowEmpty) :=
  declarative_top needed

theorem needed_admissible : (actual needed).Admissible :=
  ⟨rfl,by simp [actual,Actual.input,needed,nest,Actual.decl]⟩

def parsed := LazyParser.scan ignored
theorem parsed_yes : parsed.isSome = true := by cbv

theorem authored_fallback : (parsed.get parsed_yes).val.code = ignored :=
  (parsed.get parsed_yes).property

end Yulang.I143.C684.LazyAudit

#print axioms Yulang.I143.C684.LazyDefault.fallback_unused
#print axioms Yulang.I143.C684.LazyDefault.retain
#print axioms Yulang.I143.C684.LazyResume.readback
#print axioms Yulang.I143.C684.LazyAudit.authored_fallback
#print axioms Yulang.I143.C684.LazyAudit.needed_typed
