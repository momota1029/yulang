import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Proof645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- Byte position in the actual declaration block, including any binary
role/impl blocks before it. No adapter-local offset is used. -/
def roleToken646 (f : Source2) (i : Nat) (ls : List String)
    (before token : String) (isDefault : Bool) : WrittenToken645 :=
  ⟨i, partSite (f.rowAt i) ls before token, token, isDefault⟩

def RoleLeafTypeWritten646 (bytes : ByteArray) (f : Source2)
    (v : LeafOrigin) (o : WrittenToken645) : Prop :=
  OriginalTokenBytes645 bytes o ∧
    ((v.impl.outputs = [(v.slot,.ordinary (.named v.ty.nominal))] ∧
      f.rows[v.row]? = some (.legacy (.impl v.impl)) ∧
      o = roleToken646 f v.row ([v.impl.header] ++ v.impl.scopes.map Scope.emit)
        (I122.assocPrefix v.slot) v.ty.nominal false) ∨
    (v.impl.outputs = [] ∧ f.rows[v.holder]? = some (.legacy (.role v.role)) ∧
      ∃ k, v.role.types[k]? = some (v.slot, some v.ty.nominal) ∧
      o = roleToken646 f v.holder ([v.role.header] ++ (v.role.types.take k).map typeLine)
        (I122.assocPrefix v.slot) v.ty.nominal true))

def RoleLeafBodyWritten646 (bytes : ByteArray) (f : Source2)
    (v : LeafOrigin) (o : WrittenToken645) : Prop :=
  OriginalTokenBytes645 bytes o ∧
    ((v.impl.body = some (v.role.method,.string v.body.text) ∧
      f.rows[v.row]? = some (.legacy (.impl v.impl)) ∧
      o = roleToken646 f v.row
        ([v.impl.header] ++ v.impl.scopes.map Scope.emit ++ v.impl.outputs.map outLine)
        (bodyPrefix v.role.method) (Body.string v.body.text).emit false) ∨
    (v.impl.body = none ∧ f.rows[v.holder]? = some (.legacy (.role v.role)) ∧
      v.role.defaultBody = some (v.role.method,.string v.body.text) ∧
      o = roleToken646 f v.holder
        ([v.role.header] ++ v.role.types.map typeLine ++ [v.role.signature])
        (bodyPrefix v.role.method) (Body.string v.body.text).emit true))

def RoleOriginsWritten646 (bytes : ByteArray) (f : Source2)
    (z : ProducerOrigin) (l r : WrittenLeaf645) : Prop :=
  RoleLeafTypeWritten646 bytes f z.left l.ty ∧ RoleLeafBodyWritten646 bytes f z.left l.body ∧
  RoleLeafTypeWritten646 bytes f z.right r.ty ∧ RoleLeafBodyWritten646 bytes f z.right r.body

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
