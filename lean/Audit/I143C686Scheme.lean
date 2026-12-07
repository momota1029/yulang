import Yulang.I143MinimalUnion686
import Yulang.I143CertifiedRigid679

namespace Yulang.I143.C686.SchemeAudit
open Yulang.I143.C679
open CommonEffectClauses (Clause Atom)
open CommonEffectPackedClauses (pack typeAtoms)
open MinimalUnion (source target)

theorem fixture_rejected :
    CertifiedRigid.accepted (typeAtoms MinimalUnion.fixture) = false := by
  cases checked : CertifiedRigid.accepted (typeAtoms MinimalUnion.fixture)
  · rfl
  · exact False.elim (MinimalUnion.no_simple_gate_widening ((CertifiedRigid.accepted_exact _).mp checked))

def names : Fin 2 → (Fin 1 ⊕ Option Empty) :=
  Fin.cases (.inl 0) (fun _ => .inr none)

def scopeClause : Clause 0 (Option Empty) :=
  ⟨1,[.tyLe (source.rename names) (target.rename names)]⟩

theorem packed_real : pack scopeClause = MinimalUnion.fixture := rfl

theorem scoped_rejected : CertifiedRigid.checked scopeClause = false := rfl

end Yulang.I143.C686.SchemeAudit

open Yulang.I143.C686
#print axioms RowSchemeImage.image_exact
#print axioms RowSchemeImage.image_merge
#print axioms RowSchemeImage.pair_closed
#print axioms RowSchemeImage.no_finite_row_schemes
#print axioms SchemeKeyBoundary.action_key
#print axioms SchemeKeyBoundary.scheme_image
#print axioms SchemeKeyBoundary.full_not_exact
#print axioms SchemeKeyBoundary.authored_guard_not_exact
#print axioms PackedRowFixture.no_gate_for
#print axioms MinimalUnion.actual_atom
#print axioms MinimalUnion.models_exact
#print axioms MinimalUnion.width_clear
#print axioms MinimalUnion.no_simple_gate_widening
#print axioms SchemeAudit.packed_real
#print axioms SchemeAudit.scoped_rejected
