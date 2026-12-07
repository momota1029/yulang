import Yulang.I143DualResume684
import Audit.I143C684Universal
import Audit.I143C684DualLaws

namespace Yulang.I143.C684.DualAudit
open C682 C683 LayoutAudit LatticeAudit UniversalAudit
open Common (Ty)
open Yulang.I142.C677 (Declarative)

def maybeA : Actual.Response := .union (.record 1 a .exactEmpty) .exactEmpty
def mustB : Actual.Response := .record 1 b .exactEmpty
def different : Actual.Response := .inter maybeA mustB
def unrelated : Actual.Response := .recordDefault 8 different a
def promote : Actual.Response := .recordDefault 1 different .bottom
def reverse : Actual.Response := .recordDefault 8 (.inter mustB maybeA) b
def nested : Actual.Response := .recordDefault 8 (.union different (.record 3 b .exactEmpty)) a

#guard [unrelated,promote,reverse,nested].all (fun p =>
  let i := actual p
  (UpperResume.run i).residual.isSome && DualResume.check i &&
  (DualResume.run i).alternatives.length == 1 &&
    !(DualResume.run i).residual.isSome)

#guard (DualResume.run (actual unstable)).residual.isSome
#guard (DualResume.run (actual unstable)).alternatives.isEmpty

def parsed := DualParser.scan unrelated
theorem parsed_yes : parsed.isSome = true := by cbv
def nt := (parsed.get parsed_yes).val.normal

theorem mandatory_payload (v : Fin 2 → Ty) :
    nt.values Empty.elim v false 1 = v 1 := rfl

theorem optional_payload (v : Fin 2 → Ty) :
    nt.values Empty.elim v true 1 = .inter (v 0) (v 1) := rfl

def parsed_promote := DualParser.scan promote
theorem parsed_promote_yes : parsed_promote.isSome = true := by cbv
def pt := (parsed_promote.get parsed_promote_yes).val.normal

theorem promote_payload (v : Fin 2 → Ty) :
    pt.values Empty.elim v false 1 = .inter (v 0) (v 1) ∧
    pt.values Empty.elim v true 1 = .inter (v 0) (v 1) := ⟨rfl,rfl⟩

end Yulang.I143.C684.DualAudit

#print axioms Yulang.I143.C684.DualPiece.combine_view
#print axioms Yulang.I143.C684.DualPiece.merge
#print axioms Yulang.I143.C684.DualPiece.fill
#print axioms Yulang.I143.C684.DualResume.readback
#print axioms Yulang.I143.C684.DualAudit.mandatory_payload
#print axioms Yulang.I143.C684.DualAudit.optional_payload
#print axioms Yulang.I143.C684.DualAudit.promote_payload
