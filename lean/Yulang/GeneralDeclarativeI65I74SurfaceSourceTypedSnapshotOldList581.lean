import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotGoal581
import Yulang.GeneralDeclarativeI65I74AuthoredInspectQuery456

/-! The list parameter is specified invariant (current §6.3/§6.5).
C456's existing unary fallback is a covariant point path, not that
invariant list path. No mode is installed here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open CommonDeclaredNominalInspection (Parameter)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessConstructorModes357 (Use readUse)
open AuthoredInspectQuery456 (compileApply legacyApply)
open RoutedNominalPoint456 (cov)

def listInvariant : Parameter := ⟨.value,.invariant⟩

theorem legacy_unary_fallback_does_not_accept_the_invariant_graph_mode
    (s : GeneralDeclarativeI65.State) (arg : Expr) (k : Nat)
    (u : Use s.current.environment k 1)
    (old : legacyApply s k [arg] = none)
    (got : readUse s.current.environment k 1 = some u)
    (written : u.mode = .declared [listInvariant]) :
    compileApply s k [arg] = none := by
  have notCov : [listInvariant] ≠ [cov] := by decide
  simp [compileApply,old,got,written,notCov]

theorem legacy_unary_fallback_does_not_accept_the_invariant_runtime_mode
    (s : GeneralDeclarativeI65.State) (arg : Expr) (k : Nat)
    (old : legacyApply s k [arg] = none)
    (runtime : s.modes[k]? = some [listInvariant]) :
    compileApply s k [arg] = none := by
  have notCov : [listInvariant] ≠ [cov] := by decide
  rw [compileApply,old]
  cases h : readUse s.current.environment k 1 with
  | none => rfl
  | some u =>
    cases mode : u.mode <;> simp [mode,runtime,notCov]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
