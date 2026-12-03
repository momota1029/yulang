import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Compose599

/-! Fix the source-driven regular stage before proving it. A least item
is not a least correlated ordinary assignment. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (Head Operand Located RecBinder key listKey labelKey returned rhsType receiverType itemType)
open S1 S1.File596
open CommonNominalFullCarrier (Ty Subtype Equivalent nominal)
open GeneralNominalCommonBridge (Assignment)

inductive ItemOrigin where
  | named (i : Nat) (name tag : String)
  | recursive (i : Nat) (r : RecBinder)

structure Scheme where
  originalPrefix : S2.Prefix
  recs : List (Nat × RecBinder)
  item : ItemOrigin

def recRoster (f : File) : List (Nat × RecBinder) :=
  (I116.positions f).filterMap fun i => (I116.authoredRecAt f i).map fun r => (i,r)

def readItem (f : File) (q : Nat) (o : Operand) : Option ItemOrigin :=
  match o with
  | .variant name tag =>
    ((I116.positions f).find? fun i => atStmt f i == some (.enum name tag)).map
      fun i => .named i name tag
  | .recCall name _ =>
    ((recRoster f).find? fun ir => ir.1 < q && ir.2.name == name).map
      fun ir => .recursive ir.1 ir.2

def lowerOriginal (b : ByteArray) (q : Nat) : Option Scheme := do
  let f ← decodeOriginalAssociatedFile b
  let .call c ← atStmt f q | none
  let p ← S2.lowerOriginal b q
  let x ← readItem f q c.operand
  return ⟨p,recRoster f,x⟩

def selfRecord (l : Nat) : Ty :=
  .record l (.block [.record l (.inl 0) .emptyRecord] 0) .emptyRecord

def recipeLayers (l : Nat) (param : Ty) :
    List (CommonNominalSyntax.Layer Common.Row (Nat ⊕ CommonNominalSyntax.State Common.Row)) :=
  [.union (.record l (.inl 0) .emptyRecord) (param.map Sum.inr)]

def closePositive (l : Nat) (param : Ty) : Ty :=
  CommonNominalSyntax.graph Common.Row (.block (recipeLayers l param) 0)

def returnAt (param : Assignment) (i : Nat) (r : RecBinder) : Ty :=
  closePositive (labelKey r.field) (param (returned i)).1

def itemAt (param : Assignment) : ItemOrigin → Ty
  | .named i _ _ => nominal (key i) []
  | .recursive i r => returnAt param i r

def leastItem : ItemOrigin → Ty
  | .named i _ _ => nominal (key i) []
  | .recursive _ r => selfRecord (labelKey r.field)

def instantiateValue (s : Scheme) (param : Assignment) (n : Nat) : Ty :=
  let q := s.originalPrefix.callOwner
  if n = receiverType q then nominal listKey [.inl (itemAt param s.item)]
  else if n = itemType q then itemAt param s.item
  else
    match s.recs.find? (fun ir => ir.1 == n / 4) with
    | none => (param n).1
    | some (i,r) =>
      if n % 4 == 0 then returnAt param i r
      else if n % 4 == 1 then
        CommonNominalFullCarrier.record (labelKey r.field) (returnAt param i r) .emptyRecord
      else (param n).1

def instantiate (s : Scheme) (param : Assignment) : Assignment :=
  fun n => (instantiateValue s param n,(param n).2)

def raw (s : Scheme) : GeneralDeclarativeHead320.State :=
  ⟨⟨[],s.originalPrefix.edges⟩,s.originalPrefix.equations⟩

def bottomParams : Assignment := fun _ => (.bottom,Common.rowEmpty)

def ExactItemRead (f : File) (q : Nat) (c : Call) : ItemOrigin → Prop
  | .named i n t => c.operand = .variant n t ∧ atStmt f i = some (.enum n t)
  | .recursive i r => OriginRec f i r ∧ i < q ∧ ∃ a, c.operand = .recCall r.name a

def JointSame (m m' : Assignment) : Prop :=
  ∀ n, Equivalent (m n).1 (m' n).1 ∧ (m n).2 = (m' n).2

structure ExactScheme (f : File) (q : Nat) (c : Call) (s : Scheme) : Prop where
  prefixExact : S2.ExactPrefix f q c s.originalPrefix
  recsExact : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r
  itemExact : ExactItemRead f q c s.item
  sound : ∀ param, GeneralDeclarativeHead320.Models (raw s) (instantiate s param)
  retraction : ∀ m, GeneralDeclarativeHead320.Models (raw s) m → JointSame (instantiate s m) m
  least : ∀ m, GeneralDeclarativeHead320.Models (raw s) m →
    Subtype (instantiate s bottomParams (itemType q)).1 (m (itemType q)).1
  canonical : Equivalent (instantiate s bottomParams (itemType q)).1 (leastItem s.item)

def ScopedS4OriginalCorrelatedScheme601 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call), AuthoredFile b f → CallAt f q c →
    ∃ s, lowerOriginal b q = some s ∧ ExactScheme f q c s

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
