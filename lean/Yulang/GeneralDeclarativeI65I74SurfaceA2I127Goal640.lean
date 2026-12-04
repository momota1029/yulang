import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Physical635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- The separately fixed I-127 bridge. Agreement of physical assignments
(and the chosen written-shape interpretations in the last clause) scopes
the entire equivalence, not just its left-hand side. -/
def ScopedPhysicalModelBridgeI127640 : Prop :=
  ∀ bytes q c w, check635 bytes q c w = true →
    ∀ f p x l r, CanonicalMulti bytes q f → RawAuthored635 f p x l r →
      ∀ j,
        (∀ pair, recoverPhysical635 f w j = some pair ↔ AuthPhysical635 f l r j pair) ∧
        ∀ pair, AuthPhysical635 f l r j pair →
          (∀ a i b k, pair.slot a i = pair.slot b k → a = b ∧ i = k) ∧
          (∀ v, ∃ s, PhysicalAssignment635 pair v s) ∧
          (∀ s, ∃ v, PhysicalAssignment635 pair v s) ∧
          (∀ v s, PhysicalAssignment635 pair v s →
            (PhysicalMeaning635 pair v ↔
            (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s)) ∧
          (∀ v s inputMeaning demandMeaning, PhysicalAssignment635 pair v s →
            ShapeAnchored635 pair v inputMeaning demandMeaning →
            (RecoveredTypes635 pair v inputMeaning demandMeaning ↔
            (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s))

/-- Reuse the unchanged fixed A statement with the minimally repaired B. -/
def ScopedWrittenAndPhysicalI127640 : Prop :=
  ScopedWrittenOnlyMultiI126635 ∧ ScopedPhysicalModelBridgeI127640

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
