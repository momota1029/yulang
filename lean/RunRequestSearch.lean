import Yulang.TransferAudit

/-! Independent mutations of request certificates. Each rejection changes
    one dimension of an otherwise accepted observation. -/
namespace RequestTests
open Yulang Yulang.RequestCrossing
open Fresh.Effect.ScriptRows.CallbackState.Routing

private def table : Table :=
  ⟨[(0,[2]), (1,[4])], [⟨2,7,.glob⟩, ⟨4,7,.hidden⟩],
    [⟨0,1,.hidden,[(2,4)]⟩, ⟨1,1,.glob,[(4,4)]⟩]⟩

private def moves (fromRc : Nat) : List TransferAudit.Sample :=
  [⟨0,2,4,10,11,some 8,some (fromRc,some [],some 8)⟩,
   ⟨1,4,4,11,11,none,none⟩]

example : TransferAudit.check table [4,2] (moves 10) = true := by decide +kernel
example : TransferAudit.check table [4,2] (moves 11) = false := by decide +kernel
example : TransferAudit.check table [2,4] (moves 10) = false := by decide +kernel

private def active : Frame := ⟨5,.active [(6,20),(7,30),(6,40)]⟩
private def resume : Frame := ⟨2,.shallow [] (.resume [(5,[10])])⟩
private def plain : State := ⟨[],[10],[]⟩
private def old : State := ⟨[5],[10],[]⟩

-- The first owner 5 is hidden. Crossing the resumer exposes a different
-- occurrence with the same address. An explicit caller restriction wins.
example : MeasuredRequest.check 0 [] 6 [5] [10] old 0 [active,resume,active]
    ([(5,old),(2,plain),(5,plain)],some (5,0,20)) = true := by decide +kernel
example : MeasuredRequest.check 0 [] 6 [5] [10] old 0 [active,resume,active]
    ([(5,old)],some (5,0,20)) = false := by decide +kernel
example : MeasuredRequest.check 0 [] 6 [5] [10] old 0
    [active,⟨2,.shallow [(6,5)] (.resume [(5,[10])])⟩,active]
    ([(5,old),(2,old),(5,old)],none) = true := by decide +kernel

-- The first clause declined. The other operation between the two clauses
-- cannot be the source of a retry for this request.
private def again (cursor pc : Nat) :=
  MeasuredRequest.checkAfter 0 [] [active,resume] 6 [5] [10] plain cursor [active]
    ([(5,plain)],some (5,2,pc))
example : again 1 40 = true := by decide +kernel
example : again 2 40 = false := by decide +kernel
example : again 1 20 = false := by decide +kernel

-- Both moves remove permissions. For parent 7 only the first move
-- (11, saved activation 8) is the installation, even after a second loss.
private def via (stamp : Nat) :=
  let before : State := ⟨[1,5],[],[(1,some (11,some 8))]⟩
  let after : State := ⟨[1],[],[(1,none)]⟩
  MeasuredRequest.check 7 [(1,10,[(12, some [],none),(11, some [9],some 8)])]
    6 [1,5] [] before 0 [⟨1,.shallow [] (.invoke [5] (some (stamp,[11],[])) [])⟩,active]
    ([(1,after),(5,after)],some (5,0,20))
example : via 8 = true := by decide +kernel
example : via 9 = false := by decide +kernel

end RequestTests
