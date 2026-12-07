import Yulang.I143CandidateCheck681
import Yulang.I143FiniteBundleBasis681
import Yulang.I143FreshWitness680

namespace Yulang.I143.C681.CandidateCheckAudit
open Common (Ty Subtype)
open C680.FreeAxisFamily (input unitTy row)
open C680.RepeatedPartial (residualArrow)
open Yulang.I143.C679.NoFiniteProbes (tagged)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem upper_top_support : StableTagSupport.supported (.top : Ty) [] := by
  intro d t membership
  cases membership

theorem the_adaptive_check_accepts_the_top_candidate :
    Declarative (input 31 0 1) ((.top,Common.rowEmpty) : Computation) :=
  (CandidateCheck.one_check 31 _ [] upper_top_support).mpr (CommonEffectTypeNormalisation.subtype_top _)

private def sample (i : Nat) : Ty := residualArrow Common.rowEmpty (row 31) unitTy (tagged i)

/-- A fixed test at tag 0 would accept this type by reflexivity.
The fresh tag 1 disproves it on the actual C680 AST. -/
theorem fixed_test_counterexample :
    Subtype (sample 0) (sample 0) ∧ ¬ Subtype (sample 1) (sample 0) ∧
      ¬ Declarative (input 31 0 1) (sample 0,Common.rowEmpty) := by
  have split := C680.FreshWitness.compact_counterexample Common.rowEmpty (row 31) unitTy (tagged 0) []
  have no : ¬ Subtype (sample 1) (sample 0) := split.2
  exact ⟨Common.subtype_refl _,no,fun typed => no ((C680.RepeatedPartial.actual_repeated 31 _).mp typed (tagged 1))⟩

theorem finite_basis_with_two_named_tags :
    (FiniteBundleBasis.basis [4,12]).length = 8 :=
  FiniteBundleBasis.basis_count _

end Yulang.I143.C681.CandidateCheckAudit

#print axioms Yulang.I143.C681.FreshBit.source_trim
#print axioms Yulang.I143.C681.FreshBit.target_representative
#print axioms Yulang.I143.C681.FreshBit.source_representative
#print axioms Yulang.I143.C681.UnboundedBundles.bounded_by_support
#print axioms Yulang.I143.C681.FiniteBundleBasis.basis_count
#print axioms Yulang.I143.C681.FiniteBundleBasis.rank_basis
#print axioms Yulang.I143.C681.FiniteBundleBasis.closed_block_basis
#print axioms Yulang.I143.C681.FreshUniversal.root_fresh
#print axioms Yulang.I143.C681.FreshUniversal.lower_from_fresh
#print axioms Yulang.I143.C681.FreshUniversal.atom_to_top
#print axioms Yulang.I143.C681.FreshUniversal.self_fresh
#print axioms Yulang.I143.C681.FreshUniversal.exact_test
#print axioms Yulang.I143.C681.CandidateCheck.arbitrary_candidate
#print axioms Yulang.I143.C681.CandidateCheck.real_check
#print axioms Yulang.I143.C681.CandidateCheck.uniform_candidate
#print axioms Yulang.I143.C681.CandidateCheck.one_check
#print axioms Yulang.I143.C681.CandidateCheck.closed_check
#print axioms Yulang.I143.C681.CandidateCheckAudit.the_adaptive_check_accepts_the_top_candidate
#print axioms Yulang.I143.C681.CandidateCheckAudit.fixed_test_counterexample
#print axioms Yulang.I143.C681.CandidateCheckAudit.finite_basis_with_two_named_tags
