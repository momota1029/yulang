import Yulang.GeneralDeclarativeI65I74TypedHeadMismatchBoundary496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias)
open CommonNominalFullDemand (Head)

structure BackedNonIntHeadReceipt497 where
  equation : Equation
  tag : Head
  deriving DecidableEq

def backedNonIntReceiptFrom497 (aliasGraph : Nat → Nat → Bool) (site : Nat)
    (row : Equation) : Option BackedNonIntHeadReceipt497 := do
  let tag ← exactExpressionHead496 row.right
  if aliasGraph site row.left && decide (tag ≠ .base .int) then
    some ⟨row,tag⟩
  else none

def backedNonIntHeadReceipts497 (s : GeneralDeclarativeHead320.State) (t : Table) (site : Nat) :
    List BackedNonIntHeadReceipt497 :=
  let aliases := (projectedAliasGraph496 s t)
  (GeneralDeclarativeWitnessOrigins350.visible t).filterMap (backedNonIntReceiptFrom497 aliases site)

def BackedNonIntReceiptMeaning497 {s : GeneralDeclarativeHead320.State} {t : Table} (att : Attached s t) (site : Nat)
    (r : BackedNonIntHeadReceipt497) : Prop :=
  r.equation ∈ (restriction (support att)).equations ∧
  GeneralDeclarativeLowerKnown321.Alias (restriction (support att)) site r.equation.left ∧ r.tag ≠ .base .int ∧
  exactExpressionHead496 r.equation.right = some r.tag

theorem backed_nonint_receipt_reads_the_actual_row497 (aliasGraph : Nat → Nat → Bool) (site : Nat)
    (row : Equation) (r : BackedNonIntHeadReceipt497) :
    backedNonIntReceiptFrom497 aliasGraph site row = some r ↔
      row = r.equation ∧ aliasGraph site row.left = true ∧ r.tag ≠ .base .int ∧
      exactExpressionHead496 row.right = some r.tag := by
  rcases r with ⟨e,k⟩
  cases decoded : exactExpressionHead496 row.right with
  | none => simp [backedNonIntReceiptFrom497,decoded]
  | some tag =>
    simp [backedNonIntReceiptFrom497,decoded,Bool.and_eq_true,BackedNonIntHeadReceipt497.mk.injEq]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,rfl⟩; exact ⟨h3,h1,h2,rfl⟩
    · rintro ⟨h1,h2,h3,rfl⟩; exact ⟨⟨h2,h3⟩,h1,rfl⟩

theorem backed_nonint_receipt_list_exact497 {s : GeneralDeclarativeHead320.State} {t : Table}
    (att : Attached s t) (site : Nat) (r : BackedNonIntHeadReceipt497) :
    r ∈ backedNonIntHeadReceipts497 s t site ↔ BackedNonIntReceiptMeaning497 att site r := by
  simp only [backedNonIntHeadReceipts497,List.mem_filterMap,backed_nonint_receipt_reads_the_actual_row497,
    visible_iff att,projected_alias_graph_exact496 att,BackedNonIntReceiptMeaning497]
  constructor
  · rintro ⟨row,actual,rfl,link,ne,read⟩
    exact ⟨actual,link,ne,read⟩
  · intro yes; exact ⟨r.equation,yes.1,rfl,yes.2⟩

theorem existence_of_a_backed_head_receipt_is_exactly_the_typed_test497 {s : GeneralDeclarativeHead320.State} {t : Table}
    (att : Attached s t) (site : Nat) :
    (∃ r, r ∈ backedNonIntHeadReceipts497 s t site) ↔ checkBackedTypedNonInt496 s t site = true := by
  rw [checked_typed_nonint_reads_the_actual_supported_head496 att]
  constructor
  · rintro ⟨r,yes⟩
    obtain ⟨seen,alias,ne,read⟩ := (backed_nonint_receipt_list_exact497 att site r).mp yes
    exact ⟨r.equation,seen,alias,r.tag,ne,read⟩
  · rintro ⟨row,seen,alias,tag,ne,read⟩
    exact ⟨⟨row,tag⟩,(backed_nonint_receipt_list_exact497 att site _).mpr ⟨seen,alias,ne,read⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
