import Yulang.I143OptionalProfiles683
import Audit.I143C683Repair

namespace Yulang.I143.C683.ProfilesAudit
open C682 RepairAudit
open Common (Ty)

def parsed := RepairParser.scan leftOnly
theorem parsed_yes : parsed.isSome = true := by cbv
def shape := parsed.get parsed_yes

theorem preserved_closed_end : shape.val.normal.closed = true := rfl

theorem effective_payload (v : Fin 2 → Ty) :
    RawFlat.lookup .top (shape.val.normal.payload Empty.elim v) 1 = .union (v 0) (v 1) := rfl

end Yulang.I143.C683.ProfilesAudit

#print axioms Yulang.I143.C683.OptionalProfiles.union_field
#print axioms Yulang.I143.C683.OptionalProfiles.union_optional
#print axioms Yulang.I143.C683.OptionalProfiles.inter_field
#print axioms Yulang.I143.C683.OptionalProfiles.inter_optional
#print axioms Yulang.I143.C683.ProfilesAudit.preserved_closed_end
#print axioms Yulang.I143.C683.ProfilesAudit.effective_payload
