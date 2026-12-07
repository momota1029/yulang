import Yulang.I143OpenResume684
import Audit.I143C684Mixed

namespace Yulang.I143.C684.OpenAudit
open C682 C683 LayoutAudit LatticeAudit UniversalAudit
open MixedAudit (openSide closedSide)
open Common (Ty)

def mix : Actual.Response := .union openSide closedSide
def absent : Actual.Response := .recordDefault 8 mix unstable
def reversed : Actual.Response := .recordDefault 8 (.union closedSide openSide) unstable
def twice : Actual.Response := .recordDefault 9 absent unstable
def observed : Actual.Response := .recordDefault 1 mix unstable

#guard [absent,reversed,twice].all (fun p =>
  let i := actual p
  (MixedResume.run i).residual.isSome && OpenResume.check i &&
  (OpenResume.run i).alternatives.length == 1 &&
    !(OpenResume.run i).residual.isSome)

#guard (OpenResume.run (actual observed)).residual.isSome
#guard (OpenResume.run (actual observed)).alternatives.isEmpty

def parsed := OpenParser.scan absent
theorem parsed_yes : parsed.isSome = true := by cbv
def layout := (parsed.get parsed_yes).val.normal
theorem rosters : layout.mandatory = [8] ∧ layout.constrained = [8,1] := ⟨rfl,rfl⟩
theorem unknown_not_fallback (ls : Fin 2 → Ty) :
    ((layout.cells 8).den Empty.elim).value ls = .top := rfl

end Yulang.I143.C684.OpenAudit

#print axioms Yulang.I143.C684.OpenOnly.optional_mask
#print axioms Yulang.I143.C684.OpenOnly.profile
#print axioms Yulang.I143.C684.MixedUnion.concrete_exact
#print axioms Yulang.I143.C684.OpenDefault.concrete_exact
#print axioms Yulang.I143.C684.OpenPiece.missing
#print axioms Yulang.I143.C684.OpenResume.readback
#print axioms Yulang.I143.C684.OpenAudit.rosters
#print axioms Yulang.I143.C684.OpenAudit.unknown_not_fallback
