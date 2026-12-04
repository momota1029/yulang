import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Replay627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
open SurfaceA1Goal570 (receiverType itemType returned rhsType labelKey)

structure ProducerOrigin where
  tokenName : String
  tokenTag : String
  seed : Nat
  rootImpl : Imp
  leftImpl : Imp
  rightImpl : Imp
  rootRole : Role
  leftRole : Role
  rightRole : Role
  leftClause : Clause
  rightClause : Clause
  parameter : String
  out : String
  rhs : Rhs
  leftOut : Nat
  rightOut : Nat
  rootOut : Nat
  leftName : String
  rightName : String
  outName : String
  leftTag : String
  rightTag : String
  outTag : String
  deriving DecidableEq, Repr

/-- Read each term from its authored row, not from a receipt. Both
chosen child literal bodies are still required. -/
structure AuthoredProducer (f : Document) (c : Report) (x : ProducerOrigin) : Prop where
  producer : c.producer = f.producerRow
  consumer : c.consumer = f.consumerRow
  singleton : f.producer.receiver = .singleton x.tokenName x.tokenTag
  seed : UniqueEnumAt f.registry x.tokenName x.tokenTag x.seed
  root : Wins f.registry (.root f.producer.method) c.releaseRoot
  left : Wins f.registry (.child x.leftClause.role x.tokenName) c.left
  right : Wins f.registry (.child x.rightClause.role x.tokenName) c.right
  rootRow : ImpAt f.registry c.releaseRoot x.rootImpl
  leftRow : ImpAt f.registry c.left x.leftImpl
  rightRow : ImpAt f.registry c.right x.rightImpl
  head : x.rootImpl.head = .listVar x.parameter
  children : x.rootImpl.children = [x.leftClause,x.rightClause]
  leftBinder : x.leftClause.binder = x.parameter
  rightBinder : x.rightClause.binder = x.parameter
  rootOutput : x.rootImpl.output = some (x.out,x.rhs)
  rootRole : UniqueRoleAt f.registry x.rootImpl.role x.rootRole
  rootAssoc : x.rootRole.assoc = some x.out
  rootResult : x.rootRole.returns = x.out
  rootMethod : x.rootImpl.method = x.rootRole.method
  leftRole : UniqueRoleAt f.registry x.leftImpl.role x.leftRole
  rightRole : UniqueRoleAt f.registry x.rightImpl.role x.rightRole
  leftAssoc : x.leftRole.assoc = some x.leftClause.outName
  rightAssoc : x.rightRole.assoc = some x.rightClause.outName
  leftResult : x.leftRole.returns = "str"
  rightResult : x.rightRole.returns = "str"
  leftMethod : x.leftImpl.method = x.leftRole.method
  rightMethod : x.rightImpl.method = x.rightRole.method
  leftChildren : x.leftImpl.children = []
  rightChildren : x.rightImpl.children = []
  leftOutput : x.leftImpl.output = some (x.leftClause.outName,.named x.leftName)
  rightOutput : x.rightImpl.output = some (x.rightClause.outName,.named x.rightName)
  leftBody : I120.WrittenStringBody x.leftImpl
  rightBody : I120.WrittenStringBody x.rightImpl
  leftEnum : UniqueEnumAt f.registry x.leftName x.leftTag x.leftOut
  rightEnum : UniqueEnumAt f.registry x.rightName x.rightTag x.rightOut
  reads : ∃ env : String → Option String,
    Reads env x.leftClause.expectation x.leftName ∧
    Reads env x.rightClause.expectation x.rightName ∧
    Reads env x.rhs x.outName ∧
    (∀ v, env v ≠ none →
      x.leftClause.expectation = .outVar v ∨ x.rightClause.expectation = .outVar v)
  ctorEnum : UniqueEnumAt f.registry x.outName x.outTag x.rootOut
  ctor : x.rootImpl.body = .ctor x.outName x.outTag

def rootPoint (f : Document) (s : Seat) (d : Imp) : Point :=
  ⟨f.consumerRow,s.owner,.root,
    ⟨s.atByte,s.atByte+d.emit.utf8ByteSize⟩,d.role,receiverType f.consumerRow,receiverType f.consumerRow⟩

def itemPoint (f : Document) (s : Seat) (d : Imp) (w : Clause) : Point :=
  ⟨f.consumerRow,s.owner,.child 0,whereSite f.registry s.owner d false w,w.role,
    itemType f.consumerRow,returned f.recRow⟩

/-- One actual list head is captured; its written where, if present,
is the only reason to inspect the item. No assumed K2 proof or gate. -/
def AuthoredDemandAt (f : Document) (s : Seat) (points : List Point) : Prop :=
  ∃ (d : Imp) (r : Role) (param : String),
    ImpAt f.registry s.owner d ∧ d.head = .listVar param ∧
    UniqueRoleAt f.registry d.role r ∧ r.method = f.consumer.method ∧
    d.method = r.method ∧ r.returns = "str" ∧ I120.WrittenStringBody d ∧
    ((d.children = [] ∧ d.output = none ∧ r.assoc = none ∧ points = [rootPoint f s d]) ∨
     ∃ (w : Clause) (o v : String) (wr : Role),
      d.children = [w] ∧ d.output = some (o,.outVar v) ∧ r.assoc = some o ∧
      w.binder = param ∧ w.expectation = .outVar v ∧
      UniqueRoleAt f.registry w.role wr ∧ wr.assoc = some w.outName ∧
      points = [rootPoint f s d,itemPoint f s d w])

def AuthoredDemands (f : Document) (ds : List (Seat × List Point)) : Prop :=
  ds.Pairwise (fun a b => a.1.owner < b.1.owner) ∧
  (∀ a ∈ ds, DeclaredSeat f.registry (.root f.consumer.method) a.1 ∧ a.1.hit = true ∧
    AuthoredDemandAt f a.1 a.2) ∧
  (∀ s, DeclaredSeat f.registry (.root f.consumer.method) s → s.hit = true →
    ∃ ps, (s,ps) ∈ ds)

def authoredPoints (ds : List (Seat × List Point)) : List Point :=
  ds.flatMap Prod.snd

/-- The K2 case is a reported rejection. The otherwise branch requires
independent unique election; no selected root is assumed for K2. -/
def AuthoredOutcome (f : Document) (ds : List (Seat × List Point)) : Outcome → Prop
  | .rejectedK2 => ∃ p ∈ authoredPoints ds, p.place = .child 0
  | .kept k => (∀ p ∈ authoredPoints ds, p.place = .root) ∧
      Wins f.registry (.root f.consumer.method) k

structure Authored (f : Document) (c : Report) (x : ProducerOrigin)
    (ds : List (Seat × List Point)) : Prop where
  release : AuthoredProducer f c x
  names : WrittenRecUse f
  annotation : f.recursion.annotation = x.outName
  demands : AuthoredDemands f ds
  outcome : AuthoredOutcome f ds c.outcome

def returnEdge (f : Document) : Edge :=
  ⟨returned f.recRow,returned f.recRow,some (labelKey f.recursion.field)⟩

def listEdge (f : Document) : Edge :=
  ⟨receiverType f.consumerRow,returned f.recRow,none⟩

/-- The exact labelled endpoints of the principal, reachable graph
from the actual syntax: one outer item edge, one genuine record
back-edge, no RHS alias and no edge from an unused position. -/
def CanonicalEdges (f : Document) (e : Edge) : Prop :=
  e = listEdge f ∨ e = returnEdge f

def ExactGraph (f : Document) (g : FreshGraph) : Prop :=
  g.round = 1 ∧ g.recOwner = f.recRow ∧ g.rawItem = itemType f.consumerRow ∧
  g.actualItem = returned f.recRow ∧ g.rhs = rhsType f.recRow ∧
  g.field = labelKey f.recursion.field ∧ g.fieldSite = f.fieldSite ∧
  g.recCallSite = f.recCallSite ∧
  g.rawIntervals = [(rhsType f.recRow,returned f.recRow),
    (returned f.recRow,itemType f.consumerRow),(itemType f.consumerRow,returned f.recRow)] ∧
  g.rawEdges = [⟨receiverType f.consumerRow,itemType f.consumerRow,none⟩,
    ⟨itemType f.consumerRow,returned f.recRow,some (labelKey f.recursion.field)⟩,returnEdge f] ∧
  g.edges = [listEdge f,returnEdge f]

def writtenReturn (f : Document) (i : Issuer) (p : Point) : Option Return :=
  match p.place with
  | .root => none
  | .child _ => some ⟨p,f.recRow,1,i,[returnEdge f]⟩

def ExactRelease (f : Document) (c : Report) (x : ProducerOrigin) (b : Release) : Prop :=
  b.root = c.releaseRoot ∧ b.left = c.left ∧ b.right = c.right ∧ b.seed = x.seed ∧
  OrderedExact f.registry (.root f.producer.method) b.rootTape ∧
  OrderedExact f.registry (.child x.leftClause.role x.tokenName) b.leftTape ∧
  OrderedExact f.registry (.child x.rightClause.role x.tokenName) b.rightTape ∧
  b.writes = [⟨I118.address f.size c.releaseRoot .first,
    whereSite f.registry c.releaseRoot x.rootImpl false x.leftClause,x.leftOut⟩,
    ⟨I118.address f.size c.releaseRoot .second,
      whereSite f.registry c.releaseRoot x.rootImpl true x.rightClause,x.rightOut⟩,
    ⟨I118.address f.size c.releaseRoot .parent,
      outputSite f.registry c.releaseRoot x.rootImpl x.out x.rhs,x.rootOut⟩] ∧
  b.issuer = ⟨f.producerRow,c.releaseRoot⟩ ∧ b.complete = true

def ExactRead (f : Document) (c : Report) (x : ProducerOrigin) (g : FreshRead) : Prop :=
  let out := I118.address f.size c.releaseRoot .parent
  g.grant = ⟨⟨f.producerRow,c.releaseRoot⟩,out,f.useSite,1⟩ ∧ g.before = none ∧
  g.read = x.rootOut ∧ g.equality = ⟨out,argumentSlot f,.equal⟩ ∧ g.round = 1

def ExactWire (f : Document) (c : Report) (x : ProducerOrigin)
    (ds : List (Seat × List Point)) (w : Wire) : Prop :=
  ExactRelease f c x w.release ∧ ExactRead f c x w.read ∧ ExactGraph f w.graph ∧
  OrderedExact f.registry (.root f.consumer.method) w.candidateTape ∧
  w.points = authoredPoints ds ∧
  w.returns = (authoredPoints ds).filterMap (writtenReturn f ⟨f.producerRow,c.releaseRoot⟩)

/-- Frozen I-121. The only actual inputs are the original bytes and
occurrence. The witnesses are source judgments, not supplied checker
data. K2 rejection is one outcome of a checked report, not successful
role selection. -/
def ScopedCanonicalRecursiveReleaseI121 : Prop :=
  ∀ bytes q,
    (∀ f, Canonical bytes q f → ∀ c x ds, Authored f c x ds →
      ∃ w, ExactWire f c x ds w ∧ checkOriginal bytes q c w = true) ∧
    (∀ c w, checkOriginal bytes q c w = true →
      ∃ f x ds, Canonical bytes q f ∧ Authored f c x ds ∧ ExactWire f c x ds w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
