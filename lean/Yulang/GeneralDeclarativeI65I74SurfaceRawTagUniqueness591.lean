import Yulang.GeneralDeclarativeI65I74SurfaceRawByteReceipts591

/-! A valid raw slot cannot be given an arbitrary authored tag even if
both its payload and numerical equation ordinal are kept unchanged. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1.S2 S1.S2.S3
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)

theorem exact_raw_equation_at_same_ordinal_determines_its_full_tag
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {a b : RawEquationSeed}
    (ha : OriginalRawEquationSeed f q c p a) (hb : OriginalRawEquationSeed f q c p b)
    (index : a.ordinal = b.ordinal) : a.row = b.row ∧ a.tag = b.tag := by
  obtain ⟨aAt,sa⟩ := ha
  obtain ⟨bAt,sb⟩ := hb
  rw [index] at aAt
  have same := Option.some.inj (aAt.symm.trans bAt)
  refine ⟨same,?_⟩
  cases ta : a.tag <;> cases tb : b.tag <;> rw [ta] at sa <;> rw [tb] at sb
  · have bad := congrArg Equation.left (sa.symm.trans (same.trans sb.2))
    simp only [RootRow,NamedItemRow,receiverType,itemType] at bad
    omega
  · obtain ⟨r,h,e⟩ := sb
    have bad := congrArg Equation.left (sa.symm.trans (same.trans e))
    simp only [RootRow,RecRhsRow,receiverType,rhsType] at bad
    omega
  · have bad := congrArg Equation.left (sa.2.symm.trans (same.trans sb))
    simp only [RootRow,NamedItemRow,receiverType,itemType] at bad
    omega
  · have out := congrArg Equation.right (sa.2.symm.trans (same.trans sb.2))
    have names := (Expr.nominal.inj out).1
    unfold key at names
    congr 1
    omega
  · obtain ⟨r,h,e⟩ := sb
    have bad := congrArg Equation.left (sa.2.symm.trans (same.trans e))
    simp only [NamedItemRow,RecRhsRow,itemType,rhsType] at bad
    omega
  · obtain ⟨r,h,e⟩ := sa
    have bad := congrArg Equation.left (e.symm.trans (same.trans sb))
    simp only [RootRow,RecRhsRow,receiverType,rhsType] at bad
    omega
  · obtain ⟨r,h,e⟩ := sa
    have bad := congrArg Equation.left (e.symm.trans (same.trans sb.2))
    simp only [NamedItemRow,RecRhsRow,itemType,rhsType] at bad
    omega
  · obtain ⟨r,hr,er⟩ := sa
    obtain ⟨t,ht,et⟩ := sb
    have names := congrArg Equation.left (er.symm.trans (same.trans et))
    simp only [RecRhsRow,rhsType] at names
    congr 1
    omega

theorem retagging_a_real_source_slot_cannot_still_attest_that_slot
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {a : RawEquationSeed}
    (ha : OriginalRawEquationSeed f q c p a) (tag : EquationTag) (wrong : tag ≠ a.tag) :
    ¬ OriginalRawEquationSeed f q c p {a with tag := tag} := by
  intro hb
  exact wrong (exact_raw_equation_at_same_ordinal_determines_its_full_tag hb ha rfl).2

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
