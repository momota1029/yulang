import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Prepare601

/-! S5a fixes only the §6.4 roster for the already-known outer list
head. Authored seats and the checked-table executor are intentionally
different descriptions. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located key listKey receiverType itemType)
open S1 S1.File596
open CommonNominalFullCarrier (nominal)

structure Seat where
  roleOwner : Nat
  implOwner : Nat
  ordinal : Nat
  deriving DecidableEq, Repr

/-- Direct source relation. No lowerer, registry enumeration, selected
head, output equation or execution state occurs on this side. -/
def WrittenListSeat (f : File) (c : Call) (s : Seat) : Prop :=
  ∃ (role : Role) (decl : Impl) (v : String),
    atStmt f s.roleOwner = some (.role role) ∧
    atStmt f s.implOwner = some (.impl decl) ∧
    role.method = c.method ∧ decl.method = c.method ∧
    decl.role = role.name ∧ decl.head = .list v ∧
    s.ordinal = ((f.rows.take s.implOwner).filter
      (fun row => match row.value with | .impl _ => true | _ => false)).length

def seatOf (f : File) (c : Call) (row : S3.TypedRow) : Option Seat := do
  let roleOwner := row.declaration.role - 16
  if key roleOwner != row.declaration.role then none else do
    let .role role ← atStmt f roleOwner | none
    let [.app outer [.var _]] := row.declaration.head | none
    if role.method == c.method && outer == listKey then
      some ⟨roleOwner,row.source,row.ordinal⟩
    else none

def collect (f : File) (c : Call) (rows : List S3.TypedRow) : List Seat :=
  rows.filterMap (seatOf f c)

inductive RosterClass where
  | noSeat
  | oneSeat (candidate : Seat)
  | competing (first second : Seat) (rest : List Seat)
  deriving DecidableEq, Repr

def classify : List Seat → RosterClass
  | [] => .noSeat
  | [s] => .oneSeat s
  | a::b::rs => .competing a b rs

def rosterOriginal (b : ByteArray) (q : Nat) : Option (S4.Prepared × List Seat) := do
  let p ← S4.prepareOriginal b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations)

/-- The actual pre-write receiver is the list of this assignment's
item, not an independently selected representative. -/
def KnownListLower (p : S4.Prepared) (q : Nat) : Prop :=
  (p.leastModel (receiverType q)).1 = nominal listKey [.inl (p.leastModel (itemType q)).1]

structure ExactOriginalRoster (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : S4.Prepared) (seats : List Seat) : Prop where
  prepared : S4.ExactPreparation b f q c p
  knownList : KnownListLower p q
  membership : ∀ s, s ∈ seats ↔ WrittenListSeat f c s
  physicalOrder : seats.Pairwise (fun a b => a.ordinal < b.ordinal)

/-- Frozen at C602. Only the authored grammar and call are premises. -/
def ScopedS5OriginalListRoster602 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p seats, rosterOriginal b q = some (p,seats) ∧ ExactOriginalRoster b f q c p seats

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
