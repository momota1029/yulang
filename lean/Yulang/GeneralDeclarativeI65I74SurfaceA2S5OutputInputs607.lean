import Yulang.GeneralDeclarativeI65I74SurfaceA2S5GroundChild606
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3S2Link600

/-! Fixed source-to-output input stage. An original reservation is
not a committed write or a grant. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5
open SurfaceA1Goal570 (Located key labelKey)
open PreHead.Ground

structure LiteralInputs where
  child : ChildReceipt
  produced : GeneralDeclarations.Equation
  expected : GeneralDeclarations.Equation
  writer : S2.Reservation
  whereSite : S2.Reservation
  ctor : Nat
  deriving DecidableEq, Repr

def readInputs (b : ByteArray) (q : Nat) : Option LiteralInputs := do
  let child ← readSoleOrdinaryChild b q
  let (p,_) ← rosterOriginal b q
  let parent ← p.declarations[child.demand.parent.ordinal]?
  let [clause] := parent.declaration.requirements | none
  let [expected] := clause.outputs | none
  let [produced] := child.row.declaration.associated | none
  let .app ctor [] := produced.rhs | none
  let writer ← S2.readReservation p.scheme.originalPrefix child.row.source .implResult
  let site ← S2.readReservation p.scheme.originalPrefix child.demand.parent.implOwner .whereResult
  return ⟨child,produced,expected,writer,site,ctor⟩

structure ExactLiteralInputs (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (x : LiteralInputs) : Prop where
  clause : ∃ w parent cl, WrittenDemand b f q c p x.child.demand w ∧
    p.declarations[x.child.demand.parent.ordinal]? = some parent ∧
    parent.declaration.requirements = [cl] ∧ cl.outputs = [x.expected] ∧
    S3.WrittenPiece f x.child.demand.parent.implOwner w.expected x.expected.rhs
  literal : ∃ (d : Impl) (o : Output) (n : String) (j : Nat),
    f.rows[x.child.attempt.implOwner]? = some (⟨x.child.row.span,.impl d⟩ : Located Stmt) ∧
    S3.WrittenRow f x.child.attempt.implOwner x.child.row.span d x.child.row ∧
    d.output = some o ∧ o.rhs = .named n ∧ S3.EnumAt f n j ∧
    x.child.row.declaration.associated = [x.produced] ∧
    x.produced.rhs = .app (key j) [] ∧ x.ctor = key j
  sameField : x.produced.name = x.expected.name
  writerRead : S2.readReservation p.scheme.originalPrefix x.child.row.source .implResult = some x.writer
  whereRead : S2.readReservation p.scheme.originalPrefix x.child.demand.parent.implOwner .whereResult =
    some x.whereSite
  writerByte : x.writer.mark.span.startByte = x.produced.id
  whereByte : x.whereSite.mark.span.startByte = x.expected.id
  writerFresh : notOldInputSlot f q x.writer.id
  whereFresh : notOldInputSlot f q x.whereSite.id
  reservedDistinct : x.writer.id ≠ x.whereSite.id

/-- No supplied dictionary, assignment or output success; a computed
sole ordinary receipt is re-read from the same original input. -/
def ScopedOriginalLiteralInputs607 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call) (child : ChildReceipt),
    AuthoredFile b f → CallAt f q c → readSoleOrdinaryChild b q = some child →
    ∃ p ss x, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readInputs b q = some x ∧ x.child = child ∧ ExactLiteralInputs b f q c p x

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
