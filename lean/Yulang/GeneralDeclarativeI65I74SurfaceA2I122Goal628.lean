import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Replay628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
open SurfaceA1Goal570 (receiverType)

def WrittenRole (f : Document) (name : String) (i : Nat) (r : RoleDecl) : Prop :=
  f.decls[i]? = some (.role r) ∧ r.name = name ∧
  ∀ j rr, f.decls[j]? = some (.role rr) → rr.name = name → j = i

def WrittenEnum (f : Document) (name tag : String) (i : Nat) : Prop :=
  f.decls[i]? = some (.enum name tag) ∧
  ∀ j t, f.decls[j]? = some (.enum name t) → j = i

def WrittenImpl (f : Document) (i : Nat) (d : ImplDecl) : Prop :=
  f.decls[i]? = some (.implementation d)

def SeatWritten (f : Document) (n : Demand) (s : Seat) : Prop :=
  ∃ d, WrittenImpl f s.owner d ∧ s.atByte = declOffset f s.owner ∧
    match n with
    | .listMethod m =>
      (∃ i r, WrittenRole f d.role i r ∧ r.method = m) ∧
      (s.hit = true ↔ ∃ v, d.head = .listVar v)
    | .child role nominal => d.role = role ∧ (s.hit = true ↔ d.head = .named nominal)

def ExactTape (f : Document) (n : Demand) (ts : List Seat) : Prop :=
  ts.Pairwise (fun a b => a.owner < b.owner) ∧ ∀ s, s ∈ ts ↔ SeatWritten f n s

def Chosen (f : Document) (n : Demand) (i : Nat) : Prop :=
  (∃ s, SeatWritten f n s ∧ s.owner = i ∧ s.hit = true) ∧
  ∀ s, SeatWritten f n s → s.hit = true → s.owner = i

/-- All scopes and candidate heads use written input arguments. The
generated equality variable only occupies a named output position. -/
def OnlyProjectionAt (f : Document) (i : Nat) : Prop :=
  ∀ j d n a b, WrittenImpl f j d → d.assoc = some (n,.listProj a b) → j = i

def ClosedDefault (f : Document) (r : RoleDecl) : Prop :=
  ∀ n t, r.assoc = some (n,some t) → ∃ i tag, WrittenEnum f t tag i

def LiteralDefault (r : RoleDecl) : Prop :=
  ∀ m b, r.defaultBody = some (m,b) →
    m = r.method ∧ r.returns = "str" ∧ ∃ text, b = .literal text

/-- An explicit member wins by name. The omitted case has no way to
pretend an explicit field is absent. -/
def WrittenTypeChoice (f : Document) (ri ii : Nat) (r : RoleDecl) (d : ImplDecl)
    (member : String) (e : TypeEvidence) : Prop :=
  ClosedDefault f r ∧ WrittenEnum f e.nominal e.tag e.enumRow ∧
  ((∃ defTy, r.assoc = some (member,defTy) ∧ d.assoc = some (member,.named e.nominal) ∧
      e.origin = ⟨ii,implAssocOrigin f ii d member e.nominal,false⟩) ∨
   (r.assoc = some (member,some e.nominal) ∧ d.assoc = none ∧
      e.origin = ⟨ri,roleAssocOrigin f ri r member e.nominal,true⟩))

def WrittenBodyChoice (f : Document) (ri ii : Nat) (r : RoleDecl) (d : ImplDecl)
    (e : BodyEvidence) : Prop :=
  r.returns = "str" ∧ LiteralDefault r ∧
  ((d.methodBody = some (r.method,.literal e.text) ∧
     e.origin = ⟨ii,implBodyOrigin f ii d r.method (.literal e.text),false⟩) ∨
   (d.methodBody = none ∧ r.defaultBody = some (r.method,.literal e.text) ∧
     e.origin = ⟨ri,roleBodyOrigin f ri r r.method (.literal e.text),true⟩))

structure Originals where
  seed : String
  seedTag : String
  seedRow : Nat
  parentImpl : ImplDecl
  parentRole : RoleDecl
  parentRoleRow : Nat
  param : String
  childName : String
  parentOutput : String
  member : String
  childImpl : ImplDecl
  holder : RoleDecl
  holderRow : Nat
  outType : TypeEvidence
  childBody : BodyEvidence
  nextImpl : ImplDecl
  nextRole : RoleDecl
  nextRoleRow : Nat
  nextBody : BodyEvidence
  deriving DecidableEq, Repr

structure Authored (f : Document) (c : Claim) (a : Originals) : Prop where
  producerAt : c.producer = f.producerAt
  consumerAt : c.consumer = f.consumerAt
  producerShape : f.producer.receiver = .singleton a.seed a.seedTag
  consumerShape : f.consumer.receiver = .bound f.producer.binding
  distinctBindings : f.producer.binding ≠ f.consumer.binding
  seed : WrittenEnum f a.seed a.seedTag a.seedRow
  parentElection : Chosen f (.listMethod f.producer.method) c.parent
  parent : WrittenImpl f c.parent a.parentImpl
  parentRole : WrittenRole f a.parentImpl.role a.parentRoleRow a.parentRole
  parentHead : a.parentImpl.head = .listVar a.param
  scope : a.parentImpl.scope = some (a.param,a.childName)
  projection : a.parentImpl.assoc = some (a.parentOutput,.listProj a.param a.member)
  outerSignature : a.parentRole.assoc = some (a.parentOutput,none)
  outerReturns : a.parentRole.returns = a.parentOutput
  noParentDefaultBody : a.parentRole.defaultBody = none
  outerBody : a.parentImpl.methodBody =
    some (a.parentRole.method,.listCtor a.outType.nominal a.outType.tag)
  onlyProjection : OnlyProjectionAt f c.parent
  holderRole : WrittenRole f a.childName a.holderRow a.holder
  holderMember : ∃ defTy, a.holder.assoc = some (a.member,defTy)
  childElection : Chosen f (.child a.childName a.seed) c.child
  child : WrittenImpl f c.child a.childImpl
  childNoScope : a.childImpl.scope = none
  typeChoice : WrittenTypeChoice f a.holderRow c.child a.holder a.childImpl a.member a.outType
  bodyChoice : WrittenBodyChoice f a.holderRow c.child a.holder a.childImpl a.childBody
  nextElection : Chosen f (.listMethod f.consumer.method) c.next
  next : WrittenImpl f c.next a.nextImpl
  nextRole : WrittenRole f a.nextImpl.role a.nextRoleRow a.nextRole
  noNextType : a.nextRole.assoc = none
  noNextScope : a.nextImpl.scope = none
  noNextOutput : a.nextImpl.assoc = none
  nextBodyChoice : WrittenBodyChoice f a.nextRoleRow c.next a.nextRole a.nextImpl a.nextBody

def ExactWire (f : Document) (c : Claim) (a : Originals) (w : Wire) : Prop :=
  let projection := projectionOrigin f c.parent a.parentImpl a.parentOutput a.param a.member
  let g := generatedAt f c.parent
  let p := parentAt f c.parent
  let issuer : Issuer := ⟨f.producerAt,c.parent⟩
  ExactTape f (.listMethod f.producer.method) w.rootTape ∧
  ExactTape f (.child a.childName a.seed) w.childTape ∧
  ExactTape f (.listMethod f.consumer.method) w.nextTape ∧
  w.reservation = ⟨⟨c.parent,0,scopeOrigin f c.parent a.parentImpl a.param a.childName,
      a.holderRow,a.member,projection,a.param,g⟩,a.member,g,p⟩ ∧
  w.typeChoice = a.outType ∧ w.methodChoice = a.childBody ∧ w.nextBody = a.nextBody ∧
  w.writes = [⟨g,projection,.nominal a.outType.enumRow⟩,
    ⟨p,projection,.singletonList a.outType.enumRow⟩] ∧
  w.issuer = issuer ∧ w.complete = true ∧
  w.grant = ⟨issuer,p,useOrigin f f.producer.binding,1⟩ ∧ w.before = none ∧
  w.after = .singletonList a.outType.enumRow ∧
  w.holdingEq = ⟨p,receiverType f.consumerAt,.equal⟩

/-- Frozen I-122: the ground single-holder, single-release fragment.
There is no recursive syntax and thus no positive K2 outcome in this
target. The I-121 statement, both outcomes, and all old definitions
are unchanged. This separate extension does not assert their merger. -/
def ScopedCanonicalProjectionDefaultsI122 : Prop :=
  ∀ bytes q,
    (∀ f, Canonical bytes q f → ∀ c a, Authored f c a →
      ∃ w, ExactWire f c a w ∧ checkOriginal bytes q c w = true) ∧
    (∀ c w, checkOriginal bytes q c w = true →
      ∃ f a, Canonical bytes q f ∧ Authored f c a ∧ ExactWire f c a w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
