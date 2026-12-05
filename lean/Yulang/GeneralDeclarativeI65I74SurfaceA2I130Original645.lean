import Yulang.GeneralDeclarativeI65I74SurfaceA2I125KnownProof643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

open Yulang.RegularSchemeInference

/-- A nominal field and a companion method are separate first-tier candidates.
The old written upper-member envelope already establishes the companion name
and that its receiver is the literal constructor of the declaring struct. -/
def FirstTierCollisionWritten645 (d : UpperDoc) : Prop :=
  match d.form with
  | .field _ => False
  | .companion c _ => c.label = d.request

def firstTierCollision645 (d : UpperDoc) : Bool :=
  match d.form with
  | .field _ => false
  | .companion c _ => c.label == d.request

theorem first_tier_collision_written645 (d : UpperDoc) :
    firstTierCollision645 d = true ↔ FirstTierCollisionWritten645 d := by
  cases h : d.form <;> simp [h, firstTierCollision645, FirstTierCollisionWritten645]

/-- The original nominal field's declaration spelling, not the constructed
value's field label or the companion method spelling. -/
def nominalFieldSite645 (c : CompanionLit) : Site :=
  I122.slice ("struct " ++ c.owner ++ " { ").utf8ByteSize c.label

/-- These receipts refer to original file offsets. The legacy release and
read in the core wire are still adapter-local; their sites are not aliases
for these sites. -/
structure WrittenToken645 where
  row : Nat
  site : Site
  spelling : String
  isDefault : Bool
  deriving DecidableEq, Repr

structure WrittenLeaf645 where
  ty : WrittenToken645
  body : WrittenToken645
  deriving DecidableEq, Repr

structure OriginalReleaseRead645 where
  left : WrittenLeaf645
  right : WrittenLeaf645
  readUse : Site
  deriving DecidableEq, Repr

def OriginalTokenBytes645 (bytes : ByteArray) (w : WrittenToken645) : Prop :=
  w.site.lo < w.site.hi ∧ w.site.hi ≤ bytes.size ∧
    bytes.extract w.site.lo w.site.hi = w.spelling.toUTF8

def tokenBytes645 (bytes : ByteArray) (w : WrittenToken645) : Bool :=
  decide (w.site.lo < w.site.hi ∧ w.site.hi ≤ bytes.size) &&
    decide (bytes.extract w.site.lo w.site.hi = w.spelling.toUTF8)

theorem token_bytes_exact645 (bytes : ByteArray) (w : WrittenToken645) :
    tokenBytes645 bytes w = true ↔ OriginalTokenBytes645 bytes w := by
  simp [tokenBytes645, OriginalTokenBytes645, Bool.and_eq_true, and_assoc]

def originalRow645 (d : UpperDoc) (f : Source2) (i : Nat) : Nat :=
  d.form.extra.utf8ByteSize + f.rowAt i

/-- An exact position in an original legacy declaration block. All preceding
byte lengths come from the *multi-source* rows, not from Source2.shadow. -/
def originalToken645 (d : UpperDoc) (f : Source2) (i : Nat) (ls : List String)
    (before token : String) (isDefault : Bool) : WrittenToken645 :=
  ⟨i, partSite (originalRow645 d f i) ls before token, token, isDefault⟩

def LeafTypeWritten645 (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (v : LeafOrigin) (o : WrittenToken645) : Prop :=
  OriginalTokenBytes645 bytes o ∧
    ((v.impl.outputs = [(v.slot,.ordinary (.named v.ty.nominal))] ∧
      f.rows[v.row]? = some (.legacy (.impl v.impl)) ∧
      o = originalToken645 d f v.row ([v.impl.header] ++ v.impl.scopes.map Scope.emit)
        (I122.assocPrefix v.slot) v.ty.nominal false) ∨
    (v.impl.outputs = [] ∧ f.rows[v.holder]? = some (.legacy (.role v.role)) ∧
      ∃ k, v.role.types[k]? = some (v.slot, some v.ty.nominal) ∧
      o = originalToken645 d f v.holder ([v.role.header] ++ (v.role.types.take k).map typeLine)
        (I122.assocPrefix v.slot) v.ty.nominal true))

def LeafBodyWritten645 (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (v : LeafOrigin) (o : WrittenToken645) : Prop :=
  OriginalTokenBytes645 bytes o ∧
    ((v.impl.body = some (v.role.method,.string v.body.text) ∧
      f.rows[v.row]? = some (.legacy (.impl v.impl)) ∧
      o = originalToken645 d f v.row
        ([v.impl.header] ++ v.impl.scopes.map Scope.emit ++ v.impl.outputs.map outLine)
        (bodyPrefix v.role.method) (Body.string v.body.text).emit false) ∨
    (v.impl.body = none ∧ f.rows[v.holder]? = some (.legacy (.role v.role)) ∧
      v.role.defaultBody = some (v.role.method,.string v.body.text) ∧
      o = originalToken645 d f v.holder
        ([v.role.header] ++ v.role.types.map typeLine ++ [v.role.signature])
        (bodyPrefix v.role.method) (Body.string v.body.text).emit true))

def RetainedOriginsWritten645 (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (z : ProducerOrigin) (o : OriginalReleaseRead645) : Prop :=
  LeafTypeWritten645 bytes d f z.left o.left.ty ∧
  LeafBodyWritten645 bytes d f z.left o.left.body ∧
  LeafTypeWritten645 bytes d f z.right o.right.ty ∧
  LeafBodyWritten645 bytes d f z.right o.right.body ∧
  UpperUseWritten d f o.readUse

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
