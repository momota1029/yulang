import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Source627
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

open SurfaceA1Goal570 (receiverType itemType returned rhsType labelKey)
open SurfaceA1Goal570.S1.S2.RecursivePrincipal582
  (ValueComponent Scheme originalEdges rowCheck itemNode retNode)
open SurfaceA1Goal570.S1.S2.RecursivePrincipal582.SolvedView583 (graphOf)

structure Release where
  root : Nat
  left : Nat
  right : Nat
  seed : Nat
  rootTape : List Seat
  leftTape : List Seat
  rightTape : List Seat
  writes : List Write
  issuer : Issuer
  complete : Bool
  deriving DecidableEq, Repr

/-- The existing ground producer's exact execution, except that its
post-release continuation is not a ground receiver. All the rows
scanned here are from the real declaration prefix. -/
def produce (f : Document) : Option Release := do
  let pre := f.registry
  let .singleton item tag := f.producer.receiver | none
  let (itemPos,itemTag) ← enumOf pre item
  if tag != itemTag then none else
    let rootT := roster pre (.root f.producer.method)
    let i ← selected rootT
    let .impl d ← pre[i]? | none
    let .listVar v := d.head | none
    let r ← roleOf pre d.role
    let [l,m] := d.children | none
    let some (o,rhs) := d.output | none
    if v != l.binder || v != m.binder || r.assoc != some o || r.returns != o ||
        d.method != r.method then none else
      let lt := roster pre (.child l.role item)
      let rt := roster pre (.child m.role item)
      let il ← selected lt
      let ir ← selected rt
      let (vl,nl) ← child pre il l
      let (vr,nr) ← child pre ir m
      let env := assign l nl ++ assign m nr
      if valueOf env l.expectation != some nl || valueOf env m.expectation != some nr then none else
        let name ← valueOf env rhs
        let (j,outTag) ← enumOf pre name
        if d.body != .ctor name outTag then none else
          let atL := I118.address f.size i .first
          let atR := I118.address f.size i .second
          let atOut := I118.address f.size i .parent
          let writes := [⟨atL,whereSite pre i d false l,vl⟩,⟨atR,whereSite pre i d true m,vr⟩,
            ⟨atOut,outputSite pre i d o rhs,j⟩]
          return ⟨i,il,ir,itemPos,rootT,lt,rt,writes,⟨f.producerRow,i⟩,true⟩

structure FreshRead where
  grant : Grant
  before : Option I118.Ground
  read : Nat
  equality : Equation
  round : Nat
  deriving DecidableEq, Repr

def argumentSlot (f : Document) : Nat := returned f.consumerRow

/-- No fresh return graph exists yet. First apply the actual writes,
solve the source argument equality, and read the fresh slot. A lower
or upper edge is not used to transfer the output into this slot. -/
def releaseRead (f : Document) (b : Release) : Option FreshRead := do
  if !b.complete then none else
    let rootSlot := receiverType f.producerRow
    let itemSlot := itemType f.producerRow
    let arg := argumentSlot f
    let output := I118.address f.size b.root .parent
    let bind : Equation := ⟨output,arg,.equal⟩
    let stem : Assignment := [(rootSlot,.singletonList b.seed),(itemSlot,.nominal b.seed)]
    let before := known stem arg
    let applied := stem ++ b.writes.map (fun w => (w.address,.nominal w.value))
    let solved ← solveSingleGround applied bind
    let .nominal read ← known solved arg | none
    let .enum name tag ← f.registry[read]? | none
    let (annPos,annTag) ← enumOf f.registry f.recursion.annotation
    if (read,tag) != (annPos,annTag) || name != f.recursion.annotation then none else
      let grant : Grant := ⟨b.issuer,output,f.useSite,1⟩
      return ⟨grant,before,read,bind,1⟩

structure Edge where
  src : Nat
  target : Nat
  field : Option Nat
  deriving DecidableEq, Repr

structure FreshGraph where
  round : Nat
  recOwner : Nat
  rawItem : Nat
  actualItem : Nat
  rhs : Nat
  field : Nat
  fieldSite : Site
  recCallSite : Site
  rawIntervals : List (Nat × Nat)
  rawEdges : List Edge
  edges : List Edge
  deriving DecidableEq, Repr

def component (f : Document) : ValueComponent :=
  ⟨returned f.recRow,rhsType f.recRow,itemType f.consumerRow,labelKey f.recursion.field⟩

/-- Solve the written single record recursion, then read the actual
coalesced layers. The application gives an ordinary equality between
its item and the call's return, rather than deriving an alias from
RHS ≤ result. The exact, observationally equal reachable item and
return are one node in the canonical K2 graph (spec ch. 6, 11-28). -/
def freshGraph (f : Document) (r : FreshRead) : Option FreshGraph := do
  let a := component f
  let scheme : Scheme ← RegularSchemeInference.infer rowCheck a.graph originalEdges itemNode
  let .structural fi [childI] := graphOf scheme itemNode | none
  let .structural fr [childR] := graphOf scheme retNode | none
  if childI != retNode || childR != retNode || fi != fr || fr != a.nextLabel then none else
    let outer := receiverType f.consumerRow
    let ret := a.retSlot
    let item := a.itemSlot
    let raw := [⟨outer,item,none⟩,⟨item,a.physical childI,some fi⟩,
      ⟨ret,a.physical childR,some fr⟩]
    let solved := [⟨outer,ret,none⟩,⟨ret,a.physical childR,some fr⟩]
    return ⟨r.round,f.recRow,item,ret,a.rhsSlot,fr,f.fieldSite,f.recCallSite,
      originalEdges.map (fun (x,y) => (a.physical x,a.physical y)),raw,solved⟩

inductive Endpoint where
  | root | child (ordinal : Nat)
  deriving DecidableEq, Repr

structure Point where
  call : Nat
  owner : Nat
  place : Endpoint
  site : Site
  role : String
  raw : Nat
  inspected : Nat
  deriving DecidableEq, Repr

/-- Read candidates only for their head/where syntax, not their
election. A keep row has no extra inspection. A one-where row can
request the item along a real source site; K2 precedes selection. -/
def readSeat (f : Document) (g : FreshGraph) (s : Seat) : Option (List Point) := do
  let .impl d ← f.registry[s.owner]? | none
  let .listVar v := d.head | none
  let r ← roleOf f.registry d.role
  let .string _ := d.body | none
  if d.method != r.method || r.returns != "str" then none else
    let head : Point := ⟨f.consumerRow,s.owner,.root,⟨s.atByte,s.atByte+d.emit.utf8ByteSize⟩,
      d.role,receiverType f.consumerRow,receiverType f.consumerRow⟩
    match d.children,d.output,r.assoc with
    | [],none,none => some [head]
    | [w],some (out,.outVar x),some o => do
      let wr ← roleOf f.registry w.role
      if o != out || w.binder != v || w.expectation != .outVar x ||
          wr.assoc != some w.outName then none else
        let child : Point := ⟨f.consumerRow,s.owner,.child 0,
          whereSite f.registry s.owner d false w,w.role,g.rawItem,g.actualItem⟩
        some [head,child]
    | _,_,_ => none

structure Return where
  point : Point
  graphOwner : Nat
  round : Nat
  issuer : Issuer
  path : List Edge
  deriving DecidableEq, Repr

/-- In this solved component the only cycle is a self edge. Search the
fresh edge list, not an unsafe marker or an old transaction's output. -/
def returnAt (g : FreshGraph) (i : Issuer) (point : Point) : Option Return := do
  let edge ← g.edges.find? (fun e => e.src == point.inspected && e.target == point.inspected)
  return ⟨point,g.recOwner,g.round,i,[edge]⟩

inductive Outcome where
  | kept (selected : Nat)
  | rejectedK2
  deriving DecidableEq, Repr

structure Report where
  producer : Nat
  consumer : Nat
  releaseRoot : Nat
  left : Nat
  right : Nat
  outcome : Outcome
  deriving DecidableEq, Repr

structure Wire where
  release : Release
  read : FreshRead
  graph : FreshGraph
  candidateTape : List Seat
  points : List Point
  returns : List Return
  deriving DecidableEq, Repr

def realize (f : Document) (q : Nat) : Option (Report × Wire) := do
  if q != f.consumerRow || !checkRecUse f then none else
    let b ← produce f
    let r ← releaseRead f b
    let g ← freshGraph f r
    let tape := roster f.registry (.root f.consumer.method)
    let ps ← (tape.filter Seat.hit).mapM (readSeat f g)
    let points := ps.flatten
    let ret := points.filterMap (returnAt g b.issuer)
    let result ← if ret.isEmpty then do
      let k ← selected tape
      some (.kept k)
    else some .rejectedK2
    return (⟨f.producerRow,q,b.root,b.left,b.right,result⟩,⟨b,r,g,tape,points,ret⟩)

def checkOriginal (bytes : ByteArray) (q : Nat) (r : Report) (w : Wire) : Bool :=
  decide ((decodeDocument bytes >>= fun f => realize f q) = some (r,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
