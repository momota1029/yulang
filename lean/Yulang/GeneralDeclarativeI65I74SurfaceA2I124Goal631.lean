import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Run631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open SurfaceA1Goal570 (receiverType itemType returned)

/-- Direct occurrence of an ordinary matching declaration. No tape or
inspection receipt is a parameter. -/
def HeadHit (f : Source) (need : Request) (i : Nat) : Prop :=
  ∃ d, f.decls[i]? = some (.impl d) ∧
    match need with
    | .root m => ∃ ri r a, RoleWritten f d.role ri r ∧ r.method = m ∧ d.head = .listVar a
    | .child r s => d.role = r ∧ d.head = .named s

def SoleHead (f : Source) (n : Request) (i : Nat) : Prop :=
  HeadHit f n i ∧ ∀ j, HeadHit f n j → j = i

/-- Literal well-formedness of the role signature and both written
body slots. The selected body and its origin are not inputs. -/
def RawBody (r : Role629) (d : Impl629) : Prop :=
  r.returns = "str" ∧ DefaultString r ∧
  ((∃ t,d.body = some (r.method,.string t)) ∨
   (d.body = none ∧ ∃ t,r.defaultBody = some (r.method,.string t)))

/-- A name belonging to a syntactically written RHS according to the
same-name explicit/omitted rules; no selected origin or flag. -/
def RawType (f : Source) (r : Role629) (d : Impl629) (n a : String) : Prop :=
  (∃ k df, MemberWritten r n k df ∧ DefaultClosed f df ∧
    (d.outputs = [(n,.ordinary (.named a))] ∨ (d.outputs = [] ∧ df = some a))) ∧
  ∃ t i, EnumWritten f a t i

structure RawLeaf where
  row : Nat
  impl : Impl629
  roleRow : Nat
  role : Role629
  slot : String
  expectation : Rhs
  deriving Repr

def RawLeafWritten (f : Source) (seed : String) (w : Scope) (l : RawLeaf) : Prop :=
  w.named = some (l.slot,l.expectation) ∧
  SoleHead f (.child w.role seed) l.row ∧ f.decls[l.row]? = some (.impl l.impl) ∧
  RoleWritten f w.role l.roleRow l.role ∧ l.impl.scopes = [] ∧ l.role.types.length = 1 ∧
  RawBody l.role l.impl

/-- The only free names in the ground result are the written nominal
constants and the variables of the two written where output positions. -/
def RawReads (l r : Rhs) (a b : String) (t : Rhs) (n : String) : Prop :=
  match t with
  | .named h => h = n
  | .outVar v => (l = .outVar v ∧ a = n) ∨ (r = .outVar v ∧ b = n)

def RawAgreement (l r : Rhs) (a b : String) : Prop :=
  ∀ v, l = .outVar v → r = .outVar v → a = b

structure RawProducer where
  seedName : String
  seedTag : String
  seed : Nat
  root : Nat
  impl : Impl629
  roleRow : Nat
  role : Role629
  parameter : String
  l : Scope
  r : Scope
  left : RawLeaf
  right : RawLeaf
  output : String
  nominalRhs : Rhs
  outputName : String
  outputTag : String
  outputEnum : Nat
  deriving Repr

/-- A unique written where contains the written projected member. No
reservation, generated cell, or named-output equality is a parameter. -/
def RawHolder (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) : Prop :=
  d.head = .listVar p.binder ∧ HolderWritten f p d k w ri ∧
  (∀ j u r, HolderWritten f p d j u r → j = k) ∧
  (w.named = none ∨ ∃ e,w.named = some (p.member,e))

def RawPlacement (f : Source) (p : ProjectionAt) (x : RawProducer) : Prop :=
  (p.owner ≠ x.root ∧ x.impl.outputs = [(x.output,.ordinary x.nominalRhs)] ∧
    x.role.types = [(x.output,none)]) ∨
  (p.owner = x.root ∧ p.outputOrdinal = 1 ∧ p.output ≠ x.output ∧
    x.impl.outputs = [(x.output,.ordinary x.nominalRhs),(p.output,.project p.binder p.member)] ∧
    x.role.types = [(x.output,none),(p.output,none)] ∧
    ∃ k w ri, RawHolder f p x.impl k w ri ∧
      ((k = 0 ∧ x.left.slot = p.member ∧ ri = x.left.roleRow) ∨
       (k = 1 ∧ x.right.slot = p.member ∧ ri = x.right.roleRow)))

def RawProducerWritten (f : Source) (p : ProjectionAt) (x : RawProducer) : Prop :=
  f.producer.receiver = .singleton x.seedName x.seedTag ∧
  EnumWritten f x.seedName x.seedTag x.seed ∧ SoleHead f (.root f.producer.method) x.root ∧
  f.decls[x.root]? = some (.impl x.impl) ∧ x.impl.head = .listVar x.parameter ∧
  RoleWritten f x.impl.role x.roleRow x.role ∧
  x.impl.scopes = [x.l,x.r] ∧ x.l.binder = x.parameter ∧ x.r.binder = x.parameter ∧
  x.role.returns = x.output ∧ x.role.defaultBody = none ∧
  x.impl.body = some (x.role.method,.ctor x.outputName x.outputTag) ∧
  RawLeafWritten f x.seedName x.l x.left ∧ RawLeafWritten f x.seedName x.r x.right ∧
  (∃ a b, RawType f x.left.role x.left.impl x.left.slot a ∧
    RawType f x.right.role x.right.impl x.right.slot b ∧
    RawAgreement x.left.expectation x.right.expectation a b ∧
    RawReads x.left.expectation x.right.expectation a b x.left.expectation a ∧
    RawReads x.left.expectation x.right.expectation a b x.right.expectation b ∧
    RawReads x.left.expectation x.right.expectation a b x.nominalRhs x.outputName) ∧
  EnumWritten f x.outputName x.outputTag x.outputEnum ∧ RawPlacement f p x

def RawSafe (f : Source) (d : Impl629) (r : Role629) : Prop :=
  d.scopes = [] ∧ ((d.outputs = [] ∧ r.types = []) ∨
    (∃ n a,d.outputs = [(n,.ordinary (.named a))] ∧ r.types.length = 1 ∧ RawType f r d n a))

def RawReached (f : Source) (p : ProjectionAt) (i : Nat) (d : Impl629) (r : Role629) : Prop :=
  p.owner = i ∧ p.outputOrdinal = 0 ∧
  d.outputs = [(p.output,.project p.binder p.member)] ∧ r.types = [(p.output,none)] ∧
  ∃ w ri,d.scopes = [w] ∧ w.binder = p.binder ∧ RawHolder f p d 0 w ri

def Reaches (f : Source) (p : ProjectionAt) (i : Nat) : Prop :=
  HeadHit f (.root f.consumer.method) i ∧ ∃ d ri r, f.decls[i]? = some (.impl d) ∧
    RoleWritten f d.role ri r ∧ RawReached f p i d r

def RawConsumerWritten (f : Source) (p : ProjectionAt) (x : RawProducer) : Prop :=
  (∀ i, HeadHit f (.root f.consumer.method) i →
    ∃ d ri r, f.decls[i]? = some (.impl d) ∧ RoleWritten f d.role ri r ∧
      RawBody r d ∧ (RawSafe f d r ∨ RawReached f p i d r)) ∧
  ((p.owner ≠ x.root ∧ ∃ i,Reaches f p i) ∨
    (p.owner = x.root ∧ (∀ i, ¬ Reaches f p i) ∧ ∃ i, HeadHit f (.root f.consumer.method) i))

def RawOriginal (f : Source) (p : ProjectionAt) (x : RawProducer) : Prop :=
  ProjectionWritten f p ∧ RawProducerWritten f p x ∧ I121.WrittenRecUse (recView f) ∧
  f.recursion.annotation = x.outputName ∧ RawConsumerWritten f p x

def ResultWritten (f : Source) (p : ProjectionAt) : Result → Prop
  | .rejectedK2 => ∃ i, Reaches f p i
  | .kept i => (∀ j, ¬ Reaches f p j) ∧ SoleHead f (.root f.consumer.method) i
  | .ambiguous => (∀ j, ¬ Reaches f p j) ∧
      ∃ i j, i ≠ j ∧ HeadHit f (.root f.consumer.method) i ∧ HeadHit f (.root f.consumer.method) j

def ReportWritten (f : Source) (p : ProjectionAt) (x : RawProducer) (c : NewReport) : Prop :=
  c.producer = f.producerRow ∧ c.consumer = f.consumerRow ∧ c.root = x.root ∧
  ResultWritten f p c.outcome

/-- New fixed I-124 stage-1 statement. The forward boundary is the authored
file/call and lexical declaration observations only; the outcome and
the checked physical wire are constructed, not supplied. The reverse
direction starts from an arbitrary claimed pair accepted by that check.
The diagnostic channel ranges over well-formed declarations in this
fragment, not a new policy deciding errors in malformed declarations. -/
def ScopedCanonicalRawEarlyK2RepairI124 : Prop :=
  ∀ bytes q,
    (∀ f, Canonical bytes q f → ∀ p x, RawOriginal f p x →
      ∃ c w, ReportWritten f p x c ∧ check bytes q c w = true) ∧
    (∀ c w, check bytes q c w = true →
      ∃ f p x, Canonical bytes q f ∧ RawOriginal f p x ∧ ReportWritten f p x c)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
