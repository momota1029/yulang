import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Replay629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Goal627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open SurfaceA1Goal570 (receiverType itemType returned rhsType)

def EnumWritten (f : Source) (n t : String) (i : Nat) : Prop :=
  f.decls[i]? = some (.enum n t) ∧
    ∀ j v, f.decls[j]? = some (.enum n v) → j = i

def RoleWritten (f : Source) (n : String) (i : Nat) (r : Role629) : Prop :=
  f.decls[i]? = some (.role r) ∧ r.name = n ∧
    ∀ j s, f.decls[j]? = some (.role s) → s.name = n → j = i

def MemberWritten (r : Role629) (n : String) (i : Nat) (v : Option String) : Prop :=
  r.types[i]? = some (n,v) ∧ ∀ j u, r.types[j]? = some (n,u) → j = i

def HeadAt : Head → Prop
  | .listVar _ => True
  | .named _ => False

def SeatWritten (f : Source) (need : Request) (s : Seat) : Prop :=
  s.atByte = rowAt f s.owner ∧ ∃ d, f.decls[s.owner]? = some (.impl d) ∧
    match need with
    | .root m => (∃ ri r,RoleWritten f d.role ri r ∧ r.method = m) ∧
        (s.hit = true ↔ HeadAt d.head)
    | .child role seed => d.role = role ∧ (s.hit = true ↔ d.head = .named seed)

def Wins (f : Source) (n : Request) (i : Nat) : Prop :=
  (∃ s,SeatWritten f n s ∧ s.hit = true ∧ s.owner = i) ∧
  ∀ s,SeatWritten f n s → s.hit = true → s.owner = i

def TapeWritten (f : Source) (n : Request) (ts : List Seat) : Prop :=
  ts.Pairwise (fun a b => a.owner < b.owner) ∧
  (∀ s ∈ ts, SeatWritten f n s) ∧ (∀ s, SeatWritten f n s → s ∈ ts)

def DefaultClosed (f : Source) (d : Option String) : Prop :=
  match d with
  | none => True
  | some n => ∃ t i, EnumWritten f n t i

def DefaultString (r : Role629) : Prop :=
  r.defaultBody = none ∨ ∃ u, r.defaultBody = some (r.method,.string u)

def BodyWritten (f : Source) (ii ri : Nat) (r : Role629) (d : Impl629)
    (v : I122.BodyEvidence) : Prop :=
  r.returns = "str" ∧ DefaultString r ∧
  ((d.body = some (r.method,.string v.text) ∧
     v.origin = ⟨ii,implBodySite f ii d r.method (.string v.text),false⟩) ∨
   (d.body = none ∧ r.defaultBody = some (r.method,.string v.text) ∧
     v.origin = ⟨ri,roleBodySite f ri r r.method (.string v.text),true⟩))

def TypeWritten (f : Source) (ii ri : Nat) (r : Role629) (d : Impl629) (n : String)
    (v : I122.TypeEvidence) : Prop :=
  (∃ k df, MemberWritten r n k df ∧ DefaultClosed f df ∧
    ((d.outputs = [(n,.ordinary (.named v.nominal))] ∧
      v.origin = ⟨ii,rhsSite f ii d 0 n (.ordinary (.named v.nominal)),false⟩) ∨
     (d.outputs = [] ∧ df = some v.nominal ∧
       v.origin = ⟨ri,partSite (rowAt f ri) ([r.header] ++ (r.types.take k).map typeLine)
         (I122.assocPrefix n) v.nominal,true⟩))) ∧
   EnumWritten f v.nominal v.tag v.enumRow

structure LeafOrigin where
  row : Nat
  impl : Impl629
  holder : Nat
  role : Role629
  slot : String
  expectation : Rhs
  ty : I122.TypeEvidence
  body : I122.BodyEvidence
  deriving Repr

def LeafWritten (f : Source) (seed : String) (w : Scope) (v : LeafOrigin) : Prop :=
  w.named = some (v.slot,v.expectation) ∧ Wins f (.child w.role seed) v.row ∧
  f.decls[v.row]? = some (.impl v.impl) ∧ RoleWritten f w.role v.holder v.role ∧
  v.impl.scopes = [] ∧ v.role.types.length = 1 ∧
  TypeWritten f v.row v.holder v.role v.impl v.slot v.ty ∧
  BodyWritten f v.row v.holder v.role v.impl v.body

def ProjectionWritten (f : Source) (p : ProjectionAt) : Prop :=
  (∃ d, f.decls[p.owner]? = some (.impl d) ∧
    d.outputs[p.outputOrdinal]? = some (p.output,.project p.binder p.member)) ∧
  (∀ i j d o b m, f.decls[i]? = some (.impl d) →
    d.outputs[j]? = some (o,.project b m) → i = p.owner ∧ j = p.outputOrdinal)

def HolderWritten (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) : Prop :=
  d.scopes[k]? = some w ∧ w.binder = p.binder ∧
    (∃ r k' df, RoleWritten f w.role ri r ∧ MemberWritten r p.member k' df)

/-- Receipt fields computed from a written projection and one written
holder. This is not the executable reservation function. -/
def ReservationExact (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) (q : Reservation) : Prop :=
  q.site = p ∧ q.rhs = rhsSite f p.owner d p.outputOrdinal p.output (.project p.binder p.member) ∧
  q.holder = ri ∧ q.whereOrdinal = k ∧ q.whereSite = scopeSite f p.owner d k w ∧
  q.whereRole = w.role ∧ q.generated = 8*f.size+p.owner ∧ q.outputSlot = 9*f.size+p.owner ∧
  q.namedEquation = ⟨w.binder,w.role,k,p.member,8*f.size+p.owner⟩

def ReservationWritten (f : Source) (p : ProjectionAt) (d : Impl629) (q : Reservation) : Prop :=
  d.head = .listVar p.binder ∧
  ∃ k w ri, HolderWritten f p d k w ri ∧
    (∀ j u r, HolderWritten f p d j u r → j = k) ∧
    (w.named = none ∨ ∃ e,w.named = some (p.member,e)) ∧
    ReservationExact f p d k w ri q

structure ProducerOrigin where
  seedName : String
  seedTag : String
  seed : Nat
  root : Nat
  impl : Impl629
  rootRoleAt : Nat
  role : Role629
  parameter : String
  l : Scope
  r : Scope
  left : LeafOrigin
  right : LeafOrigin
  output : String
  nominalRhs : Rhs
  outputName : String
  outputTag : String
  outputEnum : Nat
  projected : Option Reservation
  deriving Repr

def ProducerProjectionWritten (f : Source) (p : ProjectionAt) (x : ProducerOrigin) : Prop :=
  match x.projected with
  | none =>
    p.owner ≠ x.root ∧ x.impl.outputs = [(x.output,.ordinary x.nominalRhs)] ∧
      x.role.types = [(x.output,none)]
  | some q =>
    p.owner = x.root ∧ p.outputOrdinal = 1 ∧ p.output ≠ x.output ∧
    x.impl.outputs = [(x.output,.ordinary x.nominalRhs),(p.output,.project p.binder p.member)] ∧
    x.role.types = [(x.output,none),(p.output,none)] ∧ ReservationWritten f p x.impl q ∧
    ((q.whereOrdinal = 0 ∧ x.left.slot = p.member ∧ q.holder = x.left.holder) ∨
     (q.whereOrdinal = 1 ∧ x.right.slot = p.member ∧ q.holder = x.right.holder))

def ProducerWritten (f : Source) (p : ProjectionAt) (x : ProducerOrigin) : Prop :=
  f.producer.receiver = .singleton x.seedName x.seedTag ∧
  EnumWritten f x.seedName x.seedTag x.seed ∧ Wins f (.root f.producer.method) x.root ∧
  f.decls[x.root]? = some (.impl x.impl) ∧ x.impl.head = .listVar x.parameter ∧
  RoleWritten f x.impl.role x.rootRoleAt x.role ∧
  x.impl.scopes = [x.l,x.r] ∧ x.l.binder = x.parameter ∧ x.r.binder = x.parameter ∧
  x.role.returns = x.output ∧ x.role.defaultBody = none ∧
  x.impl.body = some (x.role.method,.ctor x.outputName x.outputTag) ∧
  LeafWritten f x.seedName x.l x.left ∧ LeafWritten f x.seedName x.r x.right ∧
  (∃ env, Reads env x.left.expectation x.left.ty.nominal ∧
    Reads env x.right.expectation x.right.ty.nominal ∧ Reads env x.nominalRhs x.outputName ∧
    (∀ u, env u ≠ none → x.left.expectation = .outVar u ∨ x.right.expectation = .outVar u)) ∧
  EnumWritten f x.outputName x.outputTag x.outputEnum ∧ ProducerProjectionWritten f p x

def writtenRoot (f : Source) (i : Nat) (d : Impl629) : I121.Point :=
  ⟨f.consumerRow,i,.root,I122.slice (rowAt f i) ((Decl629.impl d).emit),d.role,
    receiverType f.consumerRow,receiverType f.consumerRow⟩
def writtenItem (f : Source) (owner ordinal : Nat) (s : Site) (r : String) : I121.Point :=
  ⟨f.consumerRow,owner,.child ordinal,s,r,itemType f.consumerRow,returned f.recRow⟩

def DemandWritten (f : Source) (p : ProjectionAt) (s : Seat) (v : Inspection) : Prop :=
  ∃ d ri r a, f.decls[s.owner]? = some (.impl d) ∧ d.head = .listVar a ∧
  RoleWritten f d.role ri r ∧ BodyWritten f s.owner ri r d v.body ∧
  ((d.scopes = [] ∧ d.outputs = [] ∧ r.types = [] ∧ v.reservation = none ∧
      v.points = [writtenRoot f s.owner d]) ∨
   (∃ w q, d.scopes = [w] ∧ w.binder = a ∧
      d.outputs = [(p.output,.project p.binder p.member)] ∧
      r.types = [(p.output,none)] ∧ p.owner = s.owner ∧ p.outputOrdinal = 0 ∧
      ReservationWritten f p d q ∧ v.reservation = some q ∧
      v.points = [writtenRoot f s.owner d,writtenItem f s.owner q.whereOrdinal q.whereSite q.whereRole]))

def DemandsWritten (f : Source) (p : ProjectionAt) (ns : List (Seat × Inspection)) : Prop :=
  ns.Pairwise (fun a b => a.1.owner < b.1.owner) ∧
  (∀ z ∈ ns, SeatWritten f (.root f.consumer.method) z.1 ∧
    z.1.hit = true ∧ DemandWritten f p z.1 z.2) ∧
  (∀ s, SeatWritten f (.root f.consumer.method) s → s.hit = true →
    ∃ v, (s,v) ∈ ns)

structure SourceEvidence where
  projection : ProjectionAt
  producer : ProducerOrigin
  demands : List (Seat × Inspection)
  blocked : Option Reservation
  deriving Repr

def PhaseWritten (f : Source) (x : SourceEvidence) (outcome : I121.Outcome) : Prop :=
  match outcome with
  | .kept k =>
    (∃ q,x.producer.projected = some q) ∧
    (∀ v ∈ x.demands, v.2.reservation = none) ∧
    Wins f (.root f.consumer.method) k ∧ x.blocked = none
  | .rejectedK2 =>
    x.producer.projected = none ∧
    (∃ q z, z ∈ x.demands ∧ z.2.reservation = some q ∧
      (∀ v ∈ x.demands, v.2.reservation ≠ none → v = z) ∧ x.blocked = some q)

def Authored (f : Source) (c : Report) (x : SourceEvidence) : Prop :=
  ProjectionWritten f x.projection ∧ ProducerWritten f x.projection x.producer ∧
  I121.WrittenRecUse (recView f) ∧ f.recursion.annotation = x.producer.outputName ∧
  c.producer = f.producerRow ∧ c.consumer = f.consumerRow ∧ c.root = x.producer.root ∧
  DemandsWritten f x.projection x.demands ∧ PhaseWritten f x c.outcome

def ExactChild (f : Source) (seed : String) (w : Scope) (x : LeafOrigin) (b : GroundChild) : Prop :=
  b.seat = x.row ∧ b.holder = x.holder ∧ TapeWritten f (.child w.role seed) b.tape ∧
  b.slot = x.slot ∧ b.ty = x.ty ∧ b.body = x.body

def ExtraWrites (x : ProducerOrigin) : List I122.ProducedWrite :=
  match x.projected with
  | none => []
  | some q =>
    let n := (if q.whereOrdinal = 0 then x.left.ty else x.right.ty).enumRow
    [⟨q.generated,q.rhs,.nominal n⟩,⟨q.outputSlot,q.rhs,.singletonList n⟩]

def ExactRelease (f : Source) (x : ProducerOrigin) (b : GroundRelease) : Prop :=
  b.base.root = x.root ∧ b.base.left = x.left.row ∧ b.base.right = x.right.row ∧
  b.base.seed = x.seed ∧ TapeWritten f (.root f.producer.method) b.base.rootTape ∧
  ExactChild f x.seedName x.l x.left b.left ∧ ExactChild f x.seedName x.r x.right b.right ∧
  b.base.leftTape = b.left.tape ∧ b.base.rightTape = b.right.tape ∧
  b.base.writes = [
    ⟨I118.address f.size x.root .first,scopeSite f x.root x.impl 0 x.l,x.left.ty.enumRow⟩,
    ⟨I118.address f.size x.root .second,scopeSite f x.root x.impl 1 x.r,x.right.ty.enumRow⟩,
    ⟨I118.address f.size x.root .parent,rhsSite f x.root x.impl 0 x.output (.ordinary x.nominalRhs),x.outputEnum⟩] ∧
  b.base.issuer = ⟨f.producerRow,x.root⟩ ∧ b.base.complete = true ∧
  b.projection = x.projected ∧ b.extraWrites = ExtraWrites x

def ExactRead (f : Source) (x : ProducerOrigin) (a : I121.FreshRead) : Prop :=
  let src := I118.address f.size x.root .parent
  a.grant = ⟨⟨f.producerRow,x.root⟩,src,useSite f,1⟩ ∧ a.before = none ∧
  a.read = x.outputEnum ∧ a.equality = ⟨src,returned f.consumerRow,.equal⟩ ∧ a.round = 1

def ExactFreshGraph (f : Source) (g : I121.FreshGraph) : Prop :=
  let v := recView f
  g.fieldSite = fieldSite f ∧ g.recCallSite = recCallSite f ∧
    I121.ExactGraph v {g with fieldSite := v.fieldSite,recCallSite := v.recCallSite}

def ExactWire (f : Source) (x : SourceEvidence) (w : Wire) : Prop :=
  ExactRelease f x.producer w.release ∧ ExactRead f x.producer w.argumentRead ∧
  ExactFreshGraph f w.freshGraph ∧ TapeWritten f (.root f.consumer.method) w.candidates ∧
  w.inspections = x.demands.map Prod.snd ∧
  w.returns = (x.demands.flatMap (fun z => z.2.points)).filterMap
     (I121.writtenReturn (recView f) ⟨f.producerRow,x.producer.root⟩) ∧
  w.blocked = x.blocked

/-- I-123. One real original and occurrence feed the executable. On
either reported outcome, the authored source judgments are independent
of parsing, lowering, and the checker. The rejection has a reserved
projection on the reached where, not a finished child write. The keep
case must have performed a real producer projection before the nominal
release; its continuing demand must not inspect the recursive item. -/
def ScopedCanonicalProjectionRecursiveReleaseI123 : Prop :=
  ∀ bytes q,
    (∀ f, Canonical bytes q f → ∀ c x, Authored f c x →
      ∃ w, ExactWire f x w ∧ checkOriginal bytes q c w = true) ∧
    (∀ c w, checkOriginal bytes q c w = true →
      ∃ f x, Canonical bytes q f ∧ Authored f c x ∧ ExactWire f x w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
