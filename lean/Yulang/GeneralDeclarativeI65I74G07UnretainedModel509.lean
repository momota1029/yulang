import Yulang.GeneralDeclarativeI65I74G07UnretainedProblem509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeEndpointRecord336 (interp)
open GeneralDeclarativeRecordResidual323 (withTail reconstruct_with_terminal)
open GeneralDeclarativeVisibleRecord326 (visible_spine)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def scalarAssign509 : Assignment := fun _ => (.base .int,Common.rowEmpty)

def assignment509 (target : Inference.Base) : Assignment := fun n =>
  if n = 0 then (interp scalarAssign509 (withTail (front509++back509) stop509),Common.rowEmpty)
  else if n = 3 then (interp scalarAssign509 (withTail back509 stop509),Common.rowEmpty)
  else if n = 4 then (interp scalarAssign509 (withTail [(40,.variable 52)] (withTail residual509 stop509)),Common.rowEmpty)
  else if n = 10 then (CommonNominalFullCarrier.variant 60 (interp scalarAssign509 (withTail residual509 stop509)),Common.rowEmpty)
  else if n = 21 then (interp scalarAssign509 (withTail residual509 stop509),Common.rowEmpty)
  else if n = 89 then (.base target,Common.rowEmpty)
  else scalarAssign509 n

def model509 (target : Inference.Base) : I72.Model :=
  ⟨assignment509 target,fun _ => none,fun _ => none⟩

theorem both_target_assignments_really_fit_the_original_snapshot509 (target : Inference.Base) :
    Fits problem509.old.state (model509 target) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro pair present
    change pair ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    let fields : CommonRoleCanonicalRows.Row Expr :=
      [(20,.variable 51),(30,Fixture508.str508),(40,.variable 52),(50,Fixture508.int508)]
    have rebuilt := reconstruct_with_terminal scalarAssign509 fields [20,40] stop509 (by decide)
    have raw := visible_spine scalarAssign509 (front509++back509) stop509
    have split := eqv_trans raw rebuilt
    change row ∈ rows509 at present
    simp only [rows509,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact eqv_refl _
    · exact eqv_refl _
    · exact split
    · exact eqv_refl _
    · exact split
    · exact eqv_refl _
    · exact eqv_refl _
  · intro row present
    change row ∈ [] at present
    cases present
  · intro row present
    change row ∈ [] at present
    cases present

theorem both_target_assignments_fit_the_full_snapshot_with_no_retention509
    (target : Inference.Base) : FitsFull problem509.state (model509 target) :=
  (fits_iff_fitsFull_liftState _ _).mp (both_target_assignments_really_fit_the_original_snapshot509 target)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
