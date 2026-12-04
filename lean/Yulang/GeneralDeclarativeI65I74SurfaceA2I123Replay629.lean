import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Source629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Replay628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open SurfaceA1Goal570 (receiverType itemType returned rhsType)

def unique {α : Type} (l : List α) : Option α :=
  match l with | [v] => some v | _ => none

def indexed (f : Source) : List Nat := List.range f.decls.length

def getRole (f : Source) (n : String) : Option (Nat × Role629) :=
  unique <| (indexed f).filterMap fun (i : Nat) =>
    match f.decls[i]? with
    | some (Decl629.role r) => if r.name == n then some (i,r) else none
    | _ => none

def getEnum (f : Source) (n : String) : Option (Nat × String) :=
  unique <| (indexed f).filterMap fun (i : Nat) =>
    match f.decls[i]? with
    | some (Decl629.enum x t) => if x == n then some (i,t) else none
    | _ => none

inductive Request where
  | root (method : String)
  | child (role input : String)
  deriving DecidableEq, Repr

def scan (f : Source) (n : Request) (i : Nat) : Option Seat := do
  let .impl d ← f.decls[i]? | none
  let hit ← match n with
  | .root m => do
      let (_,r) ← getRole f d.role
      if r.method != m then none else
        some (match d.head with | .listVar _ => true | _ => false)
  | .child r s =>
    if d.role != r then none else some (d.head == .named s)
  return ⟨i,rowAt f i,hit⟩

/-- Head/method only. No default validation, projection, or output
unification can remove a candidate from this tape. -/
def tape (f : Source) (n : Request) : List Seat := (indexed f).filterMap (scan f n)

def getMember (r : Role629) (n : String) : Option (Nat × Option String) :=
  unique <| (List.range r.types.length).filterMap fun k => do
    let (m,a) ← r.types[k]?
    if n == m then some (k,a) else none

def roleBodySite (f : Source) (i : Nat) (r : Role629) (m : String) (b : Body) : Site :=
  partSite (rowAt f i) ([r.header] ++ r.types.map typeLine ++ [r.signature]) (bodyPrefix m) b.emit

def implBodySite (f : Source) (i : Nat) (d : Impl629) (m : String) (b : Body) : Site :=
  partSite (rowAt f i) ([d.header] ++ d.scopes.map Scope.emit ++ d.outputs.map outLine)
    (bodyPrefix m) b.emit

def getBody (f : Source) (i ri : Nat) (r : Role629) (d : Impl629) : Option I122.BodyEvidence := do
  if r.returns != "str" then none else
    let deflt ← match r.defaultBody with
      | none => some none
      | some (m,.string u) =>
        if m == r.method then some (some (m,u)) else none
      | _ => none
    match d.body with
    | none => do
      let (m,u) ← deflt
      return ⟨u,⟨ri,roleBodySite f ri r m (.string u),true⟩⟩
    | some (m,.string u) =>
      if m == r.method then some ⟨u,⟨i,implBodySite f i d m (.string u),false⟩⟩ else none
    | _ => none

def getType (f : Source) (i ri : Nat) (r : Role629) (d : Impl629) (member : String) :
    Option I122.TypeEvidence := do
  let (s,deflt) ← getMember r member
  if (deflt.elim true (fun n => (getEnum f n).isSome)) == false then none else
    match d.outputs with
    | [] => do
      let n ← deflt
      let (j,t) ← getEnum f n
      let site := partSite (rowAt f ri) ([r.header] ++ (r.types.take s).map typeLine)
        (I122.assocPrefix member) n
      return ⟨n,t,j,⟨ri,site,true⟩⟩
    | [(o,.ordinary (.named n))] => do
      if o != member then none else
        let (j,t) ← getEnum f n
        return ⟨n,t,j,⟨i,rhsSite f i d 0 o (.ordinary (.named n)),false⟩⟩
    | _ => none

structure GroundChild where
  seat : Nat
  holder : Nat
  tape : List Seat
  slot : String
  ty : I122.TypeEvidence
  body : I122.BodyEvidence
  deriving DecidableEq, Repr

def groundChild (f : Source) (seed : String) (w : Scope) : Option GroundChild := do
  let (m,_) ← w.named
  let ts := tape f (.child w.role seed)
  let i ← selected ts
  let .impl d ← f.decls[i]? | none
  let (ri,r) ← getRole f w.role
  if !d.scopes.isEmpty || r.types.length != 1 then none else
    let ty ← getType f i ri r d m
    let b ← getBody f i ri r d
    return ⟨i,ri,ts,m,ty,b⟩

structure ProjectionAt where
  owner : Nat
  outputOrdinal : Nat
  output : String
  binder : String
  member : String
  deriving DecidableEq, Repr

def projectionAt (f : Source) : Option ProjectionAt :=
  unique <| (indexed f).flatMap fun (i : Nat) =>
    match f.decls[i]? with
    | some (Decl629.impl d) => (List.range d.outputs.length).filterMap fun k =>
      match d.outputs[k]? with
      | some (out,Rhs629.project b m) => some ⟨i,k,out,b,m⟩
      | _ => none
    | _ => []

/-- Desugared equality on the child's named output. This is not a
type-equality between ordinary term receiver slots. Until the holder
has completed, the target has no installed value. -/
structure NamedOutputEquality where
  ordinaryInput : String
  role : String
  child : Nat
  member : String
  target : Nat
  deriving DecidableEq, Repr

structure Reservation where
  site : ProjectionAt
  rhs : Site
  holder : Nat
  whereOrdinal : Nat
  whereSite : Site
  whereRole : String
  generated : Nat
  outputSlot : Nat
  namedEquation : NamedOutputEquality
  deriving DecidableEq, Repr

def gen (n i : Nat) : Nat := 8*n+i
def projOut (n i : Nat) : Nat := 9*n+i

/-- A topology-neutral output, not a receiver alias. The only input
is the binder already present in the holder's ordinary where. -/
def reserve (f : Source) (p : ProjectionAt) (d : Impl629) : Option Reservation := do
  let .listVar param := d.head | none
  if p.binder != param then none else
    let (k,w,ri) ← unique <| (List.range d.scopes.length).filterMap fun k => do
      let w ← d.scopes[k]?
      let (ri,r) ← getRole f w.role
      if w.binder != p.binder || (getMember r p.member).isNone then none else some (k,w,ri)
    if !(w.named.elim true (fun s => s.1 == p.member)) then none else
      return ⟨p,rhsSite f p.owner d p.outputOrdinal p.output (.project p.binder p.member),
        ri,k,scopeSite f p.owner d k w,w.role,gen f.size p.owner,projOut f.size p.owner,
        ⟨w.binder,w.role,k,p.member,gen f.size p.owner⟩⟩

structure GroundRelease where
  base : I121.Release
  left : GroundChild
  right : GroundChild
  projection : Option Reservation
  extraWrites : List I122.ProducedWrite
  deriving DecidableEq, Repr

def produce (f : Source) (p : ProjectionAt) : Option GroundRelease := do
  let .singleton seed tag := f.producer.receiver | none
  let (seedRow,seedTag) ← getEnum f seed
  if tag != seedTag then none else
    let rt := tape f (.root f.producer.method)
    let i ← selected rt
    let .impl d ← f.decls[i]? | none
    let .listVar a := d.head | none
    let (_,r) ← getRole f d.role
    let [w,z] := d.scopes | none
    let (m,wr) ← w.named
    let (n,zr) ← z.named
    let (o,.ordinary rhs)::tail := d.outputs | none
    let some (method,.ctor nm tg) := d.body | none
    if w.binder != a || z.binder != a || r.returns != o || r.method != method ||
        r.defaultBody.isSome then none else
      let l ← groundChild f seed w
      let b ← groundChild f seed z
      let wl : Clause := ⟨a,w.role,m,wr⟩
      let wz : Clause := ⟨a,z.role,n,zr⟩
      let env := assign wl l.ty.nominal ++ assign wz b.ty.nominal
      if valueOf env wr != some l.ty.nominal || valueOf env zr != some b.ty.nominal ||
          valueOf env rhs != some nm then none else
        let (outRow,outTag) ← getEnum f nm
        if tg != outTag then none else
          let (reservation,extra) ← if p.owner == i then do
              let [(po,.project pb pm)] := tail | none
              if (po,pb,pm,p.outputOrdinal) != (p.output,p.binder,p.member,1) || po == o ||
                  r.types != [(o,none),(po,none)] then none else
                let q ← reserve f p d
                let child ← match q.whereOrdinal with
                  | 0 => some l
                  | 1 => some b
                  | _ => none
                if child.slot != p.member || child.holder != q.holder then none else
                  let first : I122.ProducedWrite := ⟨q.namedEquation.target,q.rhs,.nominal child.ty.enumRow⟩
                  let .nominal v ← known [(first.address,first.value)] q.generated | none
                  let last : I122.ProducedWrite := ⟨q.outputSlot,q.rhs,.singletonList v⟩
                  some (some q,[first,last])
            else if tail.isEmpty && r.types == [(o,none)] then some (none,[]) else none
          let writes : List Write := [
            ⟨I118.address f.size i .first,scopeSite f i d 0 w,l.ty.enumRow⟩,
            ⟨I118.address f.size i .second,scopeSite f i d 1 z,b.ty.enumRow⟩,
            ⟨I118.address f.size i .parent,rhsSite f i d 0 o (.ordinary rhs),outRow⟩]
          return ⟨⟨i,l.seat,b.seat,seedRow,rt,l.tape,b.tape,writes,⟨f.producerRow,i⟩,true⟩,
            l,b,reservation,extra⟩

/-- Projection writes are applied in addition to the nominal release.
The continuation reads only the actual released nominal at the normal
fresh equality address. No auxiliary slot can grant that read. -/
def read (f : Source) (x : GroundRelease) : Option I121.FreshRead := do
  let b := x.base
  if !b.complete then none else
    let dest := returned f.consumerRow
    let src := I118.address f.size b.root .parent
    let bind : Equation := ⟨src,dest,.equal⟩
    let stem : Assignment := [(receiverType f.producerRow,.singletonList b.seed),
      (itemType f.producerRow,.nominal b.seed)]
    let old := known stem dest
    let projected := x.extraWrites.map fun w => (w.address,w.value)
    let applied := stem ++ projected ++ b.writes.map (fun w => (w.address,.nominal w.value))
    let solved ← solveSingleGround applied bind
    let .nominal i ← known solved dest | none
    let (ann,_) ← getEnum f f.recursion.annotation
    if i != ann then none else
      return ⟨⟨b.issuer,src,useSite f,1⟩,old,i,bind,1⟩

def fresh (f : Source) (r : I121.FreshRead) : Option I121.FreshGraph := do
  let g ← I121.freshGraph (recView f) r
  return {g with fieldSite := fieldSite f,recCallSite := recCallSite f}

structure Inspection where
  points : List I121.Point
  body : I122.BodyEvidence
  reservation : Option Reservation
  deriving DecidableEq, Repr

def inspect (f : Source) (p : ProjectionAt) (g : I121.FreshGraph) (s : Seat) :
    Option Inspection := do
  let .impl d ← f.decls[s.owner]? | none
  let .listVar a := d.head | none
  let (ri,r) ← getRole f d.role
  let body ← getBody f s.owner ri r d
  let root : I121.Point := ⟨f.consumerRow,s.owner,.root,
    I122.slice (rowAt f s.owner) ((Decl629.impl d).emit),d.role,
    receiverType f.consumerRow,receiverType f.consumerRow⟩
  if d.scopes.isEmpty && d.outputs.isEmpty && r.types.isEmpty then
    some ⟨[root],body,none⟩
  else do
    let [w] := d.scopes | none
    let [(o,.project pv pm)] := d.outputs | none
    if p != ⟨s.owner,0,o,pv,pm⟩ || w.binder != a || r.types != [(o,none)] then none else
      let res ← reserve f p d
      let child : I121.Point := ⟨f.consumerRow,s.owner,.child res.whereOrdinal,res.whereSite,
        res.whereRole,g.rawItem,g.actualItem⟩
      some ⟨[root,child],body,some res⟩

structure Report where
  producer : Nat
  consumer : Nat
  root : Nat
  outcome : I121.Outcome
  deriving DecidableEq, Repr

structure Wire where
  release : GroundRelease
  argumentRead : I121.FreshRead
  freshGraph : I121.FreshGraph
  candidates : List Seat
  inspections : List Inspection
  returns : List I121.Return
  blocked : Option Reservation
  deriving DecidableEq, Repr

def replay (f : Source) (q : Nat) : Option (Report × Wire) := do
  if q != f.consumerRow || !I121.checkRecUse (recView f) then none else
    let p ← projectionAt f
    let b ← produce f p
    let a ← read f b
    let g ← fresh f a
    let candidates := tape f (.root f.consumer.method)
    let inspections ← (candidates.filter Seat.hit).mapM (inspect f p g)
    let ps := inspections.flatMap Inspection.points
    let rs := ps.filterMap (I121.returnAt g b.base.issuer)
    -- Enumerate every matching inspected position and test the fresh
    -- returns before election. Output-only reservations are not edges.
    let (result,blocked) ← if rs.isEmpty then do
        if b.projection.isNone then none else
          let k ← selected candidates
          some (I121.Outcome.kept k,none)
      else do
        if b.projection.isSome then none else
          let reservation ← unique (inspections.filterMap Inspection.reservation)
          some (.rejectedK2,some reservation)
    return (⟨f.producerRow,q,b.base.root,result⟩,⟨b,a,g,candidates,inspections,rs,blocked⟩)

def checkOriginal (bytes : ByteArray) (q : Nat) (c : Report) (w : Wire) : Bool :=
  decide ((decode bytes >>= fun f => replay f q) = some (c,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
