import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Original645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

def readOriginalType645 (d : UpperDoc) (f : Source2) (v : GroundChild) : Option WrittenToken645 := do
  let .legacy (.impl impl) ← f.rows[v.seat]? | none
  let expected := v.ty.nominal
  if v.ty.origin.isDefault then
    let .legacy (.role role) ← f.rows[v.holder]? | none
    let (k, some name) ← getMember role v.slot | none
    if !impl.outputs.isEmpty || name != expected || impl.role != role.name then none else
      some (originalToken645 d f v.holder ([role.header] ++ (role.types.take k).map typeLine)
        (I122.assocPrefix v.slot) name true)
  else
    let [(slot,.ordinary (.named name))] := impl.outputs | none
    if slot != v.slot || name != expected then none else
      some (originalToken645 d f v.seat ([impl.header] ++ impl.scopes.map Scope.emit)
        (I122.assocPrefix slot) name false)

def readOriginalBody645 (d : UpperDoc) (f : Source2) (v : GroundChild) : Option WrittenToken645 := do
  let .legacy (.impl impl) ← f.rows[v.seat]? | none
  let .legacy (.role role) ← f.rows[v.holder]? | none
  if impl.role != role.name then none else
    if v.body.origin.isDefault then
      let some (name,.string body) := role.defaultBody | none
      if impl.body.isSome || name != role.method || body != v.body.text then none else
        some (originalToken645 d f v.holder ([role.header] ++ role.types.map typeLine ++ [role.signature])
          (bodyPrefix name) (Body.string body).emit true)
    else
      let some (name,.string body) := impl.body | none
      if name != role.method || body != v.body.text then none else
        some (originalToken645 d f v.seat
          ([impl.header] ++ impl.scopes.map Scope.emit ++ impl.outputs.map outLine)
          (bodyPrefix name) (Body.string body).emit false)

def readOriginalLeaf645 (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (v : GroundChild) : Option WrittenLeaf645 := do
  let t ← readOriginalType645 d f v
  let b ← readOriginalBody645 d f v
  if tokenBytes645 bytes t && tokenBytes645 bytes b then some ⟨t,b⟩ else none

def readOriginalRelease645 (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (w : UpperWire) : Option OriginalReleaseRead645 := do
  let left ← readOriginalLeaf645 bytes d f w.release.left
  let right ← readOriginalLeaf645 bytes d f w.release.right
  let (_,_,arg) ← recursiveArgument d.ordinary
  if w.originalUse.hi ≤ bytes.size &&
      decide (bytes.extract w.originalUse.lo w.originalUse.hi = arg.toUTF8) then
    some ⟨left,right,w.originalUse⟩
  else none

/-- Substitute rebuilt sites into the authoritative release and read.
The old sites are not emitted as the authoritative child origins. IDs,
type/solver data, projection and the other prelude-local bookkeeping are
unchanged. -/
def publicChild645 (v : GroundChild) (o : WrittenLeaf645) : GroundChild :=
  let ty : I122.TypeEvidence := {v.ty with origin := ⟨o.ty.row,o.ty.site,o.ty.isDefault⟩}
  let body : I122.BodyEvidence := {v.body with origin := ⟨o.body.row,o.body.site,o.body.isDefault⟩}
  {v with ty := ty, body := body}

def publicUpper645 (w : UpperWire) (o : OriginalReleaseRead645) : UpperWire :=
  let left := publicChild645 w.release.left o.left
  let right := publicChild645 w.release.right o.right
  let release : GroundRelease := {w.release with left := left, right := right}
  let read : I121.FreshRead := {w.rawRead with grant := {w.rawRead.grant with useSite := o.readUse}}
  {w with release := release, rawRead := read}

inductive MethodReport645 where
  | upper (r : UpperReport)
  | upperAmbiguous (q : Nat) (fieldSite withSite : Site)
  | role (r : Report635)
  deriving DecidableEq, Repr

inductive MethodWire645 where
  | upper (w : UpperWire) (o : OriginalReleaseRead645)
  | noConsumerWire
  | role (w : Wire635)
  deriving DecidableEq, Repr

/-- Validate the inherited producer release and the upper source shape,
without creating a first-tier winner or a consumer role goal. -/
def preflightUpper645 (d : UpperDoc) (q : Nat) : Option UpperWire := do
  if !(ownUpperMember d) then none else
    let f ← decodeTrial d.preludeOnlyText.toUTF8
    if q != f.consumerRow + d.form.rowShift || !validGroundSeparation f ||
        !nominalConstructionOK d f || !checkStaticDecls f then none else
      let use ← argumentUse d f
      if !I121.checkRecUse (recView f.shadow) then none else
        let p ← projectionAt f.shadow
        let b ← produce f.shadow p
        if p.owner != b.base.root ||
          !(b.base.root < UpperDoc.legacyLength f && b.base.left < UpperDoc.legacyLength f &&
            b.base.right < UpperDoc.legacyLength f) then none else
          let a ← read f.shadow b
          let g ← fresh f.shadow a
          let g' : I121.FreshGraph := {g with
            fieldSite := d.relocatePrelude f.fieldSite
            recCallSite := d.relocatePrelude f.recCallSite}
          return ⟨b,a,g',d.preludeShift,d.memberSite,d.receiverSite,
            use,d.argumentSite,d.requestSite⟩

/-- An admitted upper collision yields a call error, not a winning report,
a role search or a surviving consumer wire. -/
def runKnown645 (bytes : ByteArray) (q : Nat) : Option (MethodReport645 × MethodWire645) := do
  match readUpperDoc bytes with
  | some d =>
    let collision := firstTierCollision645 d
    let w ← preflightUpper645 d q
    if collision then
      let .companion c _ := d.form | none
      some (.upperAmbiguous q (nominalFieldSite645 c) d.memberSite,.noConsumerWire)
    else
      let f ← decodeTrial d.preludeOnlyText.toUTF8
      let o ← readOriginalRelease645 bytes d f w
      some (.upper (tellUpper d q),.upper (publicUpper645 w o) o)
  | none =>
    let (r,w) ← runKnown643 bytes q
    match r,w with
    | .second a,.second b => some (.role a,.role b)
    | _,_ => none

def checkKnown645 (bytes : ByteArray) (q : Nat)
    (r : MethodReport645) (w : MethodWire645) : Bool :=
  decide (runKnown645 bytes q = some (r,w))


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
