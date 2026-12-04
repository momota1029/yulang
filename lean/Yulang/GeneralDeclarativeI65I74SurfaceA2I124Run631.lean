import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Complete629

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open SurfaceA1Goal570 (receiverType itemType returned)

inductive Result where
  | kept (owner : Nat)
  | rejectedK2
  | ambiguous
  deriving DecidableEq, Repr

structure NewReport where
  producer : Nat
  consumer : Nat
  root : Nat
  outcome : Result
  deriving DecidableEq, Repr

/-- Read only input positions: head capture, then where inputs on its written
binder. Outputs, defaults, and body checks cannot erase these positions. -/
def inputPoints (f : Source) (g : I121.FreshGraph) (s : Seat) : List I121.Point :=
  match f.decls[s.owner]? with
  | some (.impl d) =>
    match d.head with
    | .listVar a =>
      let root := writtenRoot f s.owner d
      root :: ((d.scopes.zipIdx).filterMap fun (w,k) =>
        if w.binder == a then
          some ⟨f.consumerRow,s.owner,.child k,scopeSite f s.owner d k w,w.role,
            g.rawItem,g.actualItem⟩
        else none)
    | _ => []
  | _ => []

structure Early where
  candidates : List Seat
  inputs : List I121.Point
  returns : List I121.Return
  deriving DecidableEq, Repr

def early (f : Source) (g : I121.FreshGraph) (issuer : Issuer) : Early :=
  let ts := tape f (.root f.consumer.method)
  let ps := (ts.filter Seat.hit).flatMap (inputPoints f g)
  ⟨ts,ps,ps.filterMap (I121.returnAt g issuer)⟩

/-- Decision on the reached ordinary inputs, before validating body metadata
or trying to fit a related output. A tie has no elected owner. -/
def earlyDecision (e : Early) : Option Result :=
  if !e.returns.isEmpty then some .rejectedK2
  else match e.candidates.filter Seat.hit with
    | [] => none
    | [s] => some (.kept s.owner)
    | _::_::_ => some .ambiguous

/-- Once the ordinary decision is fixed, obtain metadata for all admitted
heads. The extra safe shape has one plain closed nominal associated output. -/
def inspectMetadata (f : Source) (p : ProjectionAt) (g : I121.FreshGraph)
    (s : Seat) : Option Inspection := do
  let .impl d ← f.decls[s.owner]? | none
  let (ri,r) ← getRole f d.role
  match d.scopes,d.outputs with
  | [],[(n,.ordinary (.named _))] =>
    if r.types.length != 1 then none else
      let _ ← getType f s.owner ri r d n
      let body ← getBody f s.owner ri r d
      some ⟨[writtenRoot f s.owner d],body,none⟩
  | _,_ => inspect f p g s

structure NewWire where
  release : GroundRelease
  argumentRead : I121.FreshRead
  freshGraph : I121.FreshGraph
  decisionInput : Early
  metadata : List Inspection
  blocked : Option Reservation
  deriving DecidableEq, Repr

/-- This checker certifies the well-formed-declaration fragment. On a malformed
declaration it does not adjudicate language-level diagnostic precedence:
earlyDecision and declaration-validation are separately observable stages. -/
def run (f : Source) (q : Nat) : Option (NewReport × NewWire) := do
  if q != f.consumerRow || !I121.checkRecUse (recView f) then none else
    let p ← projectionAt f
    let b ← produce f p
    let a ← read f b
    let g ← fresh f a
    let e := early f g b.base.issuer
    let outcome ← earlyDecision e
    let ms ← (e.candidates.filter Seat.hit).mapM (inspectMetadata f p g)
    let blocked ← match outcome with
      | .rejectedK2 => if b.projection.isSome then none else
          (unique (ms.filterMap Inspection.reservation)).map some
      | _ => if b.projection.isNone || !(ms.filterMap Inspection.reservation).isEmpty
          then none else some none
    return (⟨f.producerRow,q,b.base.root,outcome⟩,⟨b,a,g,e,ms,blocked⟩)

def check (bytes : ByteArray) (q : Nat) (c : NewReport) (w : NewWire) : Bool :=
  decide ((decode bytes >>= fun f => run f q) = some (c,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
