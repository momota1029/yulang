import Yulang.GeneralDeclarativeI65I74G21FiniteAlternativeAlignment537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleGraphBisimulation (Relation checkBisimulation check_bisimulation_exact)
open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)
open GeneralDeclarativeI65.I72.ObservationRawAlias471
  (ClassWire connectedKeys checkWholeClass checked_class_is_exact_for_every_name)

structure AlternativeWire537 (n : Nat) where
  rawOrdinal : Nat
  childTargets : List (Fin n)
  same : Relation n

/-- A single differing raw definition can be checked without minting a
new logical point. The primary constructor and edge ordering must come
from an already verified parent ticket; a single receipt is not
all-definition coverage. -/
def checkOwnedAlternative537 (raw : Raw537) (name : Nat) (cls : ClassWire)
    (table : GraphTable537 n) (key : Nat) (sourceEdges : List (Kind × Fin n))
    (wire : AlternativeWire537 n) : Bool :=
  checkWholeClass raw name cls &&
  match raw.equations[wire.rawOrdinal]? with
  | some row =>
    decide (row.left ∈ connectedKeys cls) && isDefinedAt row.left row &&
      match row.right with
      | .nominal other children =>
        decide (other = key) && checkBisimulation table.graph wire.same &&
          checkAlignedAlternatives537 table wire.same sourceEdges children wire.childTargets
      | _ => false
  | none => false

theorem original_alternative_receipt_uses_the_same_owner_and_every_real_operand537
    {raw name cls} {table : GraphTable537 n} {key edges wire}
    (yes : checkOwnedAlternative537 raw name cls table key edges wire = true) :
    ∃ (row : Equation) (written : List Expr),
      raw.equations[wire.rawOrdinal]? = some row ∧ Alias raw name row.left ∧
      isDefinedAt row.left row = true ∧ row.right = .nominal key written ∧
      OrderedFiniteAlignment537 table edges written wire.childTargets := by
  unfold checkOwnedAlternative537 at yes
  obtain ⟨clsOk,steps⟩ := Bool.and_eq_true_iff.mp yes
  split at steps
  · rename_i row atRow
    obtain ⟨old,form⟩ := Bool.and_eq_true_iff.mp steps
    obtain ⟨member,defined⟩ := Bool.and_eq_true_iff.mp old
    split at form
    · rename_i other kids rawForm
      obtain ⟨tag,all⟩ := Bool.and_eq_true_iff.mp form
      obtain ⟨same,bisim⟩ := Bool.and_eq_true_iff.mp tag
      have kind : other = key := of_decide_eq_true same
      exact ⟨row,kids,atRow,(checked_class_is_exact_for_every_name clsOk _).mp (of_decide_eq_true member),
        defined,by rw [rawForm,kind],
        accepted_finite_alternative_alignment_keeps_every_ordered_child537
          ((check_bisimulation_exact ..).mp bisim) all⟩
    · cases form
  · cases steps

end Yulang.G21OriginalKind535
