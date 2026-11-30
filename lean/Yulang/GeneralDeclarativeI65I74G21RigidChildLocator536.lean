import Yulang.GeneralDeclarativeI65I74G21RawFrontier536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions oldPosition anchorFor findPosition)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (Slot)

def selectedRigidChild536 (frontier : NativeFrontier536) (i : Nat) :
    Option (Inference.Base × Expr) :=
  match frontier.projected[i]?,frontier.actual[i]? with
  | some (.primitive (.scalar b) []),some raw => some (b,raw)
  | _,_ => none

theorem selected_flat_rigid_child_is_exactly_the_same_original_slot536 {frontier i b raw} :
    selectedRigidChild536 frontier i = some (b,raw) ↔
      frontier.projected[i]? = some (.primitive (.scalar b) []) ∧ frontier.actual[i]? = some raw := by
  constructor
  · intro ok
    unfold selectedRigidChild536 at ok
    split at ok
    · rename_i got e source rawAt
      have v : (got,e) = (b,raw) := Option.some.inj ok
      cases Prod.mk.inj v with
      | intro eqBase eqRaw =>
        subst got e
        exact ⟨source,rawAt⟩
    · cases ok
  · rintro ⟨h,k⟩
    simp [selectedRigidChild536,h,k]

/-- This reads the position table at the exact child slot. It does not
say that the old table can describe that position, or add a graph edge. -/
def readRigidChildLocation536 (s : State) (q : Request) (w : OriginalKindWire) (tape : List Site)
    {n : Nat} (pos : Positions n) (root : Fin n) (i : Nat) : Option (Inference.Base × Fin n) := do
  let f ← readFlatNativeFrontier536 s q w tape pos root
  let (b,raw) ← selectedRigidChild536 f i
  let coord ← findPosition pos (anchorFor (pos.cells.get root) (.argument i) raw)
  pure (b,coord)

theorem a_read_rigid_child_keeps_the_original_raw_operand_address536
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} {i b} {coord : Fin n}
    (ok : readRigidChildLocation536 s q w tape pos root i = some (b,coord)) :
    ∃ frontier raw,
      readFlatNativeFrontier536 s q w tape pos root = some frontier ∧
      frontier.projected[i]? = some (.primitive (.scalar b) []) ∧
      frontier.actual[i]? = some raw ∧
      oldPosition pos coord = anchorFor (pos.cells.get root) (.argument i) raw := by
  obtain ⟨f,frontier,res⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨base,raw⟩,both,res⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨physical,hit,done⟩ := Option.bind_eq_some_iff.mp res
  cases Option.some.inj done
  obtain ⟨p,r⟩ := selected_flat_rigid_child_is_exactly_the_same_original_slot536.mp both
  exact ⟨f,raw,frontier,p,r,GeneralDeclarativeI65.I72.ObservationAlternatives473.found_position_is_literal hit⟩

theorem a_written_binder_does_not_get_a_rigid_locator536
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} {i} {frontier : NativeFrontier536}
    (read : readFlatNativeFrontier536 s q w tape pos root = some frontier)
    {x : Nat} (binder : frontier.projected[i]? = some (.variable x)) :
    readRigidChildLocation536 s q w tape pos root i = none := by
  unfold readRigidChildLocation536 selectedRigidChild536
  simp [read,binder]

end Yulang.G21OriginalKind535
