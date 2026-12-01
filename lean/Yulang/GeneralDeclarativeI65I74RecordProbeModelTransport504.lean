import Yulang.GeneralDeclarativeI65I74OrdinaryRootModelHead504
import Yulang.GeneralDeclarativeRecordIntervals330

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation Models environment)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open CommonNominalFullCarrier (Equivalent Ty)
open GeneralDeclarativeRecordIntervals330 (direct projected_below)

/-- Same actual record-field actions, not merely an equal depth or label
multiset. Does not follow a residual record tail, a variant or a nominal child. -/
def IsRecordFieldAction504 : OriginProbeStep502 → Prop
  | .field _ => True
  | _ => False

theorem shared_record_path_preserves_equivalent_interpretations504
    {s : GeneralDeclarativeHead320.State} {physical start finish : Expr}
    {path : List OriginProbeStep502}
    (m : Assignment) (fit : Models s m) (vars : Mode → Nat → Ty)
    (seen : OriginProbe502 s.equations physical path finish) :
    (∀ step ∈ path, IsRecordFieldAction504 step) →
    ∀ {leaf}, OriginProbe502 [] start path leaf →
    Equivalent (value vars .actual start) (value (environment m) .actual physical) →
    Equivalent (value vars .actual leaf) (value (environment m) .actual finish) := by
  induction seen generalizing start with
  | here =>
    intro _ leaf original same
    cases an_empty_written_probe_does_not_change_its_expression503 original
    exact same
  | chase row _ ih =>
    intro fields leaf original same
    exact ih fields original (eqv_trans same (fit.2 _ row))
  | @field rawField rest result label tail next ih =>
    intro fields leaf original same
    have subfield : ∀ step ∈ rest, IsRecordFieldAction504 step :=
      fun step present => fields step (List.mem_cons_of_mem _ present)
    cases original with
    | chase noRow _ => cases noRow
    | field originalField =>
      have forward := projected_below label false (direct ..) (direct ..) same.1
      have reverse := projected_below label false (direct ..) (direct ..) same.2
      exact ih subfield originalField ⟨forward,reverse⟩
  | variant _ _ =>
    intro fields
    exact False.elim (fields _ List.mem_cons_self)
  | primitive _ _ _ _ =>
    intro fields
    exact False.elim (fields _ List.mem_cons_self)
  | nominal _ _ _ =>
    intro fields
    exact False.elim (fields _ List.mem_cons_self)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
