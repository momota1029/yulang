import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameChain597

/-! Scope of the uncommitted ordinary prefix for option 2. Raw logical
variables, physical row addresses and source-output reservations are
separate sorts of records. No registry, selection or model is an input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Operand receiverType itemType returned rhsType RootRow
  NamedItemRow RecRhsRow RecBinder)
open S1 S1.File596 S1.Frame597
open GeneralDeclarativeHead320 (Equation)

inductive OrdinaryOrigin where
  | root (q : Nat) (call : Span)
  | namedItem (q i : Nat) (statement : Span)
  | recursiveRhs (i : Nat) (binder : RecBinder)
  deriving DecidableEq, Repr

def OrdinaryOrigin.equation : OrdinaryOrigin → Equation
  | .root q _ => RootRow q
  | .namedItem q i _ => NamedItemRow q i
  | .recursiveRhs i r => RecRhsRow i r

inductive OutputKind where
  | implResult
  | whereResult
  deriving DecidableEq, Repr

def OutputKind.bit : OutputKind → Nat
  | .implResult => 0
  | .whereResult => 1

def OutputKind.site : OutputKind → Site
  | .implResult => .implRhs
  | .whereResult => .whereRhs

def slotId (rowCount owner : Nat) (kind : OutputKind) : Nat :=
  4 * rowCount + 2 * owner + kind.bit

structure Reservation where
  source : Nat
  implOrdinal : Nat
  kind : OutputKind
  id : Nat
  mark : Mark
  raw : Span
  deriving DecidableEq, Repr

structure Prefix where
  callOwner : Nat
  rows : List OrdinaryOrigin
  edges : List (Nat × Nat)
  eqAddresses : List Nat
  edgeAddresses : List Nat
  preSteps : List Step
  reservations : List Reservation
  deriving DecidableEq

def Prefix.equations (p : Prefix) : List Equation := p.rows.map OrdinaryOrigin.equation

def recursiveAt (x : Located Stmt × Nat) : Option (Nat × RecBinder) :=
  match x.1.value with
  | .recursive r => some (x.2,recOf x.1.span r)
  | _ => none

def writtenItem (q : Nat) (o : Operand) (x : Located Stmt × Nat) : Option OrdinaryOrigin :=
  match o,x.1.value with
  | .variant n t,.enum en et =>
    if n = en ∧ t = et then some (.namedItem q x.2 x.1.span) else none
  | _,_ => none

def transferEdges (q : Nat) (o : Operand) (x : Nat × RecBinder) : List (Nat × Nat) :=
  match o with
  | .recCall n _ => if x.1 < q ∧ x.2.name = n then
      [(returned x.1,itemType q),(itemType q,returned x.1)] else []
  | _ => []

def outputKindFor (site : Site) : Option OutputKind :=
  match site with
  | .implRhs => some .implResult
  | .whereRhs => some .whereResult
  | _ => none

def reservationOf (f : File) (kid : Mark × Span) : Option Reservation := do
  let k ← outputKindFor kid.1.site
  return ⟨kid.1.owner,I116.priorImplCount f kid.1.owner,k,
    slotId f.rows.length kid.1.owner k,kid.1,kid.2⟩

def makePrefix (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) : Prefix :=
  let table := p.file.rows.zipIdx
  let recs := table.filterMap recursiveAt
  let rows := .root q (c.span s.span) ::
    (table.filterMap (writtenItem q c.operand) ++ recs.map fun (i,r) => .recursiveRhs i r)
  let edges := (recs.map fun (i,_) => (rhsType i,returned i)) ++
    recs.flatMap (transferEdges q c.operand)
  ⟨q,rows,edges,List.range rows.length,List.range edges.length,[],
    p.children.filterMap (reservationOf p.file)⟩

/-- The only original entry takes bytes and a physical call ordinal.
Unlike a selection entry this also lowers truly ambiguous and late
mismatch inputs. No output RHS is evaluated to generate ordinary rows. -/
def lowerOriginal (b : ByteArray) (q : Nat) : Option Prefix := do
  let p ← recoverLexicalTransfer b
  let s ← p.file.rows[q]?
  let .call c := s.value | none
  return makePrefix p q s c

def checkPrefix (b : ByteArray) (q : Nat) (candidate : Prefix) : Bool :=
  match lowerOriginal b q with
  | none => false
  | some p => decide (p = candidate)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
