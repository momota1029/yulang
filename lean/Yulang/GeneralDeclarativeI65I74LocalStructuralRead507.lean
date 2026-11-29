import Yulang.GeneralDeclarativeI65I74LocalReadOperations507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)

mutual
/-- At a fixed capture, examine each physical row in order, and combine only
the first working child proof at each position, never a Cartesian catalogue. -/
def localStructuralWire507 (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506)
    (c : Nat → Capture) (m : Mode) (n : Nat) : Expr → Option G06ReadWire499
  | .variable a =>
    keepCheckedOldWire507 (checkG06Read499 s c m n (.variable a))
      (fixedVariableWireFromTable507 tab c m n a)
  | .variant t e =>
    firstCheckedOldWire507 (structuralPhysicalPlacements506 s n (structuralUnaryChild506 t))
      (checkG06Read499 s c m n (.variant t e)) fun (row,k) =>
        (localStructuralWire507 s tab c m k e).map (.unary row k)
  | .record t e f =>
    firstCheckedOldWire507 (structuralPhysicalPlacements506 s n (structuralBinaryChildren506 (some t)))
      (checkG06Read499 s c m n (.record t e f)) fun (row,l,r) => do
        let x ← localStructuralWire507 s tab c m l e
        let y ← localStructuralWire507 s tab c m r f
        pure (.binary row l r x y)
  | .join e f =>
    firstCheckedOldWire507 (structuralPhysicalPlacements506 s n (structuralBinaryChildren506 none))
      (checkG06Read499 s c m n (.join e f)) fun (row,l,r) => do
        let x ← localStructuralWire507 s tab c m l e
        let y ← localStructuralWire507 s tab c m r f
        pure (.binary row l r x y)
  | .primitive k es =>
    firstCheckedOldWire507 (structuralPhysicalPlacements506 s n (structuralApplicationChildren506 (.primitive k es)))
      (checkG06Read499 s c m n (.primitive k es)) fun (row,ns) =>
        (localStructuralForest507 s tab c m es ns).map (.app row)
  | .nominal k es =>
    firstCheckedOldWire507 (structuralPhysicalPlacements506 s n (structuralApplicationChildren506 (.nominal k es)))
      (checkG06Read499 s c m n (.nominal k es)) fun (row,ns) =>
        (localStructuralForest507 s tab c .actual es ns).map (.app row)
termination_by code => sizeOf code

def localStructuralForest507 (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506)
    (c : Nat → Capture) (m : Mode) : List Expr → List Nat → Option G06ReadForest499
  | [],[] => some .nil
  | e::es,n::ns =>
    keepCheckedOldWire507 (fun w => decide (w.names = n::ns) && checkG06ReadForest499 s c m (e::es) w) (do
      let x ← localStructuralWire507 s tab c m n e
      let y ← localStructuralForest507 s tab c m es ns
      pure (.cons n x y))
  | [],_::_ => none
  | _::_,[] => none
termination_by codes _ => sizeOf codes
end

theorem local_structural_wire_always_passes_old_checker507
    (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506)
    (c : Nat → Capture) (m : Mode) (n : Nat) (e : Expr) {w : G06ReadWire499}
    (found : localStructuralWire507 s tab c m n e = some w) :
    checkG06Read499 s c m n e w = true := by
  cases e <;> rw [localStructuralWire507] at found
  · exact (keep_checked_wire_exact507 .. |>.mp found).2
  all_goals exact first_checked_old_wire_really_checks507 found

theorem local_structural_forest_passes_with_its_actual_names507
    (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506)
    (c : Nat → Capture) (m : Mode) (es : List Expr) (ns : List Nat) {w : G06ReadForest499}
    (found : localStructuralForest507 s tab c m es ns = some w) :
    w.names = ns ∧ checkG06ReadForest499 s c m es w = true := by
  cases es <;> cases ns <;> rw [localStructuralForest507] at found
  · cases found
    exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · have h := (keep_checked_wire_exact507 .. |>.mp found).2
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
