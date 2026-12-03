import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PreInspect603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Padding603

/-! Freeze S5b's first actual child-head read. Distinguish a written
demand, an attempted source head, and an observation of the actual
prepared item. Nothing here judges a return path or chooses a child. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Head key listKey labelKey itemType)
open S1 S1.File596 S4 S5

structure Demand where
  callOwner : Nat
  parent : Seat
  childRole : Nat
  capturedBinder : Nat
  itemPort : Nat
  clauseByte : Nat
  outputByte : Nat
  deriving DecidableEq, Repr

inductive ExpectedHead where
  | rigid (ctor : Nat)
  | genericList
  deriving DecidableEq, Repr

structure Attempt where
  implOwner : Nat
  implOrdinal : Nat
  expected : ExpectedHead
  affirmed : Bool
  deriving DecidableEq, Repr

inductive OuterRead where
  | named (declOwner ctor port : Nat)
  | recordRoot (recOwner label localEntry port : Nat)
  deriving DecidableEq, Repr

inductive Trace where
  | noUniqueRoot
  | noWrittenWhere (root : Seat)
  | noChildHead (demand : Demand)
  | inspected (demand : Demand) (rootRead : OuterRead) (attempts : List Attempt)
  deriving DecidableEq, Repr

def headPattern : List GeneralDeclarationPatterns.Pattern → Option ExpectedHead
  | [.app k []] => some (.rigid k)
  | [.app k [.var _]] => if k == listKey then some .genericList else none
  | _ => none

def compareOuter : OuterRead → ExpectedHead → Bool
  | .named _ k _, .rigid j => k == j
  | _, _ => false

def collectChildHeads (rows : List S3.TypedRow) (role : Nat) :
    List (Nat × Nat × ExpectedHead) :=
  rows.filterMap fun row =>
    if row.declaration.role == role then
      (headPattern row.declaration.head).map (fun h => (row.source,row.ordinal,h))
    else none

/-- The named branch reads the ordinary model directly. The recursive
branch reads a record at the already-certified literal solver layout;
it does not follow the record's payload or use a cache edge. -/
def readPreparedOuter (p : S4.Prepared) (q : Nat) : Option OuterRead := do
  match p.scheme.item with
  | .named i _ _ =>
    let .nominal k [] := (p.leastModel (itemType q)).1 | none
    if k == key i then some (.named i k (itemType q)) else none
  | .recursive i r =>
    let layout := layoutFor p.scheme i
    let entry ← (layout.body (labelKey r.field) (S4.bottomParams (SurfaceA1Goal570.returned i)).1)[layout.entry]?
    let .record l (.inl _) .emptyRecord ← readPaddingPath entry [.left,.left] | none
    let port ← layout.ports[layout.entry]?
    return .recordRoot i l layout.entry port

def runOriginal (b : ByteArray) (q : Nat) : Option Trace := do
  let (p,ss) ← rosterOriginal b q
  match ss with
  | [root] => do
    let (captured,row) ← readUniqueRootOriginal b q
    if captured != root then none else
      match row.declaration.requirements with
      | [] => some (.noWrittenWhere root)
      | [cl] => do
        let [.var binder] := cl.arguments | none
        let [out] := cl.outputs | none
        if binder != key root.implOwner then none else
        let d : Demand := ⟨q,root,cl.role,binder,itemType q,cl.id,out.id⟩
        let possible := collectChildHeads p.declarations cl.role
        if possible.isEmpty then some (.noChildHead d) else do
          let observed ← readPreparedOuter p q
          return .inspected d observed (possible.map fun (i,j,h) =>
            ⟨i,j,h,compareOuter observed h⟩)
      | _ => none
  | _ => some .noUniqueRoot

/-- The reference head reads the original enum declaration, not typed
head matching; a generic list is the authored list pattern. -/
def WrittenExpected (f : File) : Head → ExpectedHead → Prop
  | .named n,h => ∃ j tag, atStmt f j = some (.enum n tag) ∧ h = .rigid (key j)
  | .list _,h => h = .genericList

def WrittenAttempt (f : File) (w : Where) (a : Attempt) : Prop :=
  ∃ d, atStmt f a.implOwner = some (.impl d) ∧ d.role = w.role ∧
    a.implOrdinal = ((f.rows.take a.implOwner).filter fun row =>
      match row.value with | .impl _ => true | _ => false).length ∧
    WrittenExpected f d.head a.expected

def WrittenDemand (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : S4.Prepared) (d : Demand) (w : Where) : Prop :=
  ∃ row, PreInspectionSource b f q c p d.parent row ∧
    d.callOwner = q ∧ d.capturedBinder = key d.parent.implOwner ∧ d.itemPort = itemType q ∧
    WrittenWhereSeatReceipt b f q d.parent row w ∧
    ∃ (j : Nat) (role : Role) (cl : GeneralDeclarations.Clause) (out : GeneralDeclarations.Equation),
      S3.RoleAt f w.role j role ∧ d.childRole = key j ∧
      row.declaration.requirements = [cl] ∧ cl.id = d.clauseByte ∧
      cl.outputs = [out] ∧ out.id = d.outputByte

/-- Reference observation: anchored source item and the actual value,
with explicit record entry/port. It does not assert a field was followed. -/
def ExactOuter (f : File) (q : Nat) (c : Call) (p : S4.Prepared) : OuterRead → Prop
  | .named i k port =>
    ∃ n tag, p.scheme.item = .named i n tag ∧ atStmt f i = some (.enum n tag) ∧
      c.operand = .variant n tag ∧ k = key i ∧ port = itemType q ∧
      (p.leastModel (itemType q)).1 = CommonNominalFullCarrier.nominal (key i) []
  | .recordRoot i l entry port =>
    ∃ r arg, p.scheme.item = .recursive i r ∧ OriginRec f i r ∧
      i < q ∧ c.operand = .recCall r.name arg ∧ l = labelKey r.field ∧
      entry = (FieldLayout.aliased i q).entry ∧
      (FieldLayout.aliased i q).ports[entry]? = some port ∧ port = itemType q ∧
      (p.leastModel (itemType q)).1 =
        (FieldLayout.aliased i q).packed l (S4.bottomParams (SurfaceA1Goal570.returned i)).1

def CorrectMark (outer : OuterRead) (a : Attempt) : Prop :=
  a.affirmed = true ↔ ∃ (o k q : Nat), outer = .named o k q ∧ a.expected = .rigid k

def ExactFirstInspection (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : S4.Prepared) (ss : List Seat) : Trace → Prop
  | .noUniqueRoot => ∀ d, ss ≠ [d]
  | .noWrittenWhere root =>
    ss = [root] ∧ ∃ row d, PreInspectionSource b f q c p root row ∧
      atStmt f root.implOwner = some (.impl d) ∧ d.whereClause = none
  | .noChildHead demand =>
    ss = [demand.parent] ∧ ∃ w, WrittenDemand b f q c p demand w ∧
      ∀ a, ¬ WrittenAttempt f w a
  | .inspected demand outer attempts =>
    ss = [demand.parent] ∧ ∃ w, WrittenDemand b f q c p demand w ∧
      ExactOuter f q c p outer ∧ attempts ≠ [] ∧
      (∀ a, a ∈ attempts ↔ WrittenAttempt f w a ∧ CorrectMark outer a) ∧
      attempts.Pairwise (fun a b => a.implOrdinal < b.implOrdinal)

/-- Fixed S5b target, before any K2 decision. Original bytes and a
written call are the only two premises. -/
def ScopedS5bOriginalFirstInspection604 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p ss t, rosterOriginal b q = some (p,ss) ∧
      ExactOriginalRoster b f q c p ss ∧ runOriginal b q = some t ∧
      ExactFirstInspection b f q c p ss t

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
