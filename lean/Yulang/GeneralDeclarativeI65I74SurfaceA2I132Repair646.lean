import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Original646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

def readRoleType646 (f : Source2) (v : GroundChild) : Option WrittenToken645 := do
  let .legacy (.impl impl) ← f.rows[v.seat]? | none
  let expected := v.ty.nominal
  if v.ty.origin.isDefault then
    let .legacy (.role role) ← f.rows[v.holder]? | none
    let (k, some name) ← getMember role v.slot | none
    if !impl.outputs.isEmpty || name != expected || impl.role != role.name then none else
      some (roleToken646 f v.holder ([role.header] ++ (role.types.take k).map typeLine)
        (I122.assocPrefix v.slot) name true)
  else
    let [(slot,.ordinary (.named name))] := impl.outputs | none
    if slot != v.slot || name != expected then none else
      some (roleToken646 f v.seat ([impl.header] ++ impl.scopes.map Scope.emit)
        (I122.assocPrefix slot) name false)

def readRoleBody646 (f : Source2) (v : GroundChild) : Option WrittenToken645 := do
  let .legacy (.impl impl) ← f.rows[v.seat]? | none
  let .legacy (.role role) ← f.rows[v.holder]? | none
  if impl.role != role.name then none else
    if v.body.origin.isDefault then
      let some (name,.string body) := role.defaultBody | none
      if impl.body.isSome || name != role.method || body != v.body.text then none else
        some (roleToken646 f v.holder ([role.header] ++ role.types.map typeLine ++ [role.signature])
          (bodyPrefix name) (Body.string body).emit true)
    else
      let some (name,.string body) := impl.body | none
      if name != role.method || body != v.body.text then none else
        some (roleToken646 f v.seat
          ([impl.header] ++ impl.scopes.map Scope.emit ++ impl.outputs.map outLine)
          (bodyPrefix name) (Body.string body).emit false)

def readRoleLeaf646 (bytes : ByteArray) (f : Source2)
    (v : GroundChild) : Option WrittenLeaf645 := do
  let t ← readRoleType646 f v
  let b ← readRoleBody646 f v
  if tokenBytes645 bytes t && tokenBytes645 bytes b then some ⟨t,b⟩ else none

/-- Only the four producer-origin sites and their authored declarations
are republished. The old role election, read, graph, input and demand
endpoints, metadata, reservations and actual solver payload are unchanged. -/
def publicRole646 (w : Wire635) (l r : WrittenLeaf645) : Wire635 :=
  {w with release := {w.release with
    left := publicChild645 w.release.left l, right := publicChild645 w.release.right r}}

inductive MethodWire646 where
  | upper (w : UpperWire) (o : OriginalReleaseRead645)
  | noConsumerWire
  | role (w : Wire635) (left right : WrittenLeaf645)
  deriving DecidableEq, Repr

/-- Reuse the frozen dispatcher. Only successful role-route claims pass
through the new original-source certification. -/
def runKnown646 (bs : ByteArray) (q : Nat) : Option (MethodReport645 × MethodWire646) := do
  let (r,w) ← runKnown645 bs q
  match w with
  | .upper u o => some (r,.upper u o)
  | .noConsumerWire => some (r,.noConsumerWire)
  | .role v =>
    let f ← decodeTrial bs
    let l ← readRoleLeaf646 bs f v.release.left
    let rr ← readRoleLeaf646 bs f v.release.right
    some (r,.role (publicRole646 v l rr) l rr)

def checkKnown646 (bs : ByteArray) (q : Nat)
    (r : MethodReport645) (w : MethodWire646) : Bool :=
  decide (runKnown646 bs q = some (r,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
