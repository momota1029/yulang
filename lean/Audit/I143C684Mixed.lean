import Yulang.I143MixedResume684
import Audit.I143C684Lazy

namespace Yulang.I143.C684.MixedAudit
open C682 C683 LayoutAudit LatticeAudit UniversalAudit
open Common (Ty)
def openSide : Actual.Response := .required 1 a
def closedSide : Actual.Response := .record 2 b .exactEmpty
def split : Actual.Response := .inter openSide closedSide
def missing : Actual.Response := .recordDefault 8 split a
def swapped : Actual.Response := .recordDefault 8 (.inter closedSide openSide) a
def promote : Actual.Response := .recordDefault 1 split unstable

#guard [missing,swapped,promote].all (fun p =>
  let i := actual p
  (LazyResume.run i).residual.isSome && MixedResume.check i &&
  (MixedResume.run i).alternatives.length == 1 &&
    !(MixedResume.run i).residual.isSome)

#guard (MixedResume.run (actual unstable)).residual.isSome

def parsed := MixedParser.scan missing
theorem parsed_yes : parsed.isSome = true := by cbv
def layout := (parsed.get parsed_yes).val.normal
theorem shapes : layout.keys false = [8,1,2] ∧ layout.keys true = [8,2] := ⟨rfl,rfl⟩

def parsed_pop := MixedParser.scan promote
theorem parsed_pop_yes : parsed_pop.isSome = true := by cbv
def layout_pop := (parsed_pop.get parsed_pop_yes).val.normal
theorem default_at_unconstrained (v : Fin 2 → Ty) :
    layout_pop.values Empty.elim v false 1 = .bottom ∧ layout_pop.values Empty.elim v true 1 = .bottom :=
  ⟨rfl,rfl⟩

end Yulang.I143.C684.MixedAudit

#print axioms Yulang.I143.C684.MixedSplit.concrete_exact
#print axioms Yulang.I143.C684.MixedPiece.make_view
#print axioms Yulang.I143.C684.MixedPiece.either
#print axioms Yulang.I143.C684.MixedResume.readback
#print axioms Yulang.I143.C684.MixedAudit.shapes
#print axioms Yulang.I143.C684.MixedAudit.default_at_unconstrained
