import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574

/-! I-111 S2: fixed written typing and constraint target.
The output contains no inferred recursive head or selected instance. -/

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2

open Yulang.GeneralDeclarativeHead320 (Equation)

inductive Scalar
  | unitArg
  | intParam
  | strResult
  deriving DecidableEq, Repr

inductive ItemOrigin
  | writtenEnum (owner : Nat) (name tag : String)
  | earlierReturn (owner : Nat) (name param : String) (arg : Nat)
  deriving DecidableEq, Repr

structure CallTyping where
  owner : Nat
  callSpan : Span
  unitSpan : Span
  argument : Scalar
  result : Scalar
  listCtor : Nat
  receiverSlot : Nat
  itemSlot : Nat
  item : ItemOrigin
  writtenRoles : List (Nat × String)
  rootRole : Option (Nat × String)
  deriving DecidableEq, Repr

structure RecTyping where
  owner : Nat
  param : String
  annotation : Span
  argument : Scalar
  returnedSlot : Nat
  rhsSlot : Nat
  fieldKey : Nat
  deriving DecidableEq, Repr

structure TypedPrefix where
  call : CallTyping
  recs : List RecTyping
  equations : List Equation
  intervals : List (Nat × Nat)

def suffixSpan (inner : Span) (n : Nat) : Span :=
  ⟨inner.endByte - n,inner.endByte⟩

/-- Exact source evidence for the literal unit argument. Merely
declaring one numeric slot to be the unit argument is not evidence. -/
def UnitWritten (f : File) (c : Call) (sp : Span) : Prop :=
  sp = suffixSpan c.site 2 ∧ Span.inside c.site sp = true ∧
    sourceSlice f sp = "()".toUTF8.data.toList

/-- Each written matching role has an actual result-tag token. This
is not a proof that an arbitrary interpolation in an impl is typed. -/
def ResultSignatureAt (f : File) (c : Call) (i : Nat) (n : String) : Prop :=
  ∃ row b recv sig, f.statements[i]? = some row ∧
    row.value = .role n b recv c.method sig ∧
    Span.inside sig (suffixSpan sig 3) = true ∧
    sourceSlice f (suffixSpan sig 3) = "str".toUTF8.data.toList

/-- Structural value origin. Passing a recursive reference over the
call preserves its return slot; there is no structural observation of
the associated recursive head in this judgment. -/
def WrittenItem (f : File) (q : Nat) (c : Call) (o : ItemOrigin) : Prop :=
  match c.item.value,o with
  | .variant n tag, .writtenEnum i nn tt =>
    n = nn ∧ tag = tt ∧ EnumAt f i n tag ∧ SourceItem f c.item.value (.inl i)
  | .recCall n k, .earlierReturn i nn param kk =>
    n = nn ∧ k = kk ∧ i < q ∧ SourceItem f c.item.value (.inr i) ∧
      ∃ r, RecAt f i r ∧ r.name = n ∧ r.param = param
  | _,_ => False

def intAnnotationSpan (row : Located Statement) (r : RecBinder) : Span :=
  let a := row.span.startByte + ("my " ++ r.name ++ "(" ++ r.param ++ ": ").utf8ByteSize
  ⟨a,a+3⟩

def WrittenRec (f : File) (entry : RecTyping) : Prop :=
  ∃ row r, f.statements[entry.owner]? = some row ∧ row.value = .recursive r ∧
    entry.param = r.param ∧ entry.annotation = intAnnotationSpan row r ∧
    Span.inside row.span entry.annotation = true ∧
    sourceSlice f entry.annotation = "int".toUTF8.data.toList ∧ entry.argument = .intParam ∧
    entry.returnedSlot = returned entry.owner ∧ entry.rhsSlot = rhsType entry.owner ∧
    entry.returnedSlot ≠ entry.rhsSlot ∧ entry.fieldKey = labelKey r.field

structure ExactCallTyping (f : File) (q : Nat) (c : Call) (k : CallTyping) : Prop where
  owner : k.owner = q
  callSpan : k.callSpan = c.site
  unit : UnitWritten f c k.unitSpan
  argument : k.argument = .unitArg
  result : k.result = .strResult
  listCtor : k.listCtor = listKey
  receiverSlot : k.receiverSlot = receiverType q
  itemSlot : k.itemSlot = itemType q
  itemOrigin : WrittenItem f q c k.item
  allWrittenRoleCandidates : k.writtenRoles = methodRoles f c
  actualResultSignatures : ∀ i n, (i,n) ∈ k.writtenRoles → ResultSignatureAt f c i n
  uniqueRootRole : ∀ i n, k.rootRole = some (i,n) ↔ RootRole f c i n

structure ExactPrefix (f : File) (q : Nat) (c : Call) (t : Tape) (p : TypedPrefix) : Prop where
  exactReadbackAtCall : t.callOwner = q ∧ (t.atStatement q).map Located.value = some (.invocation c)
  exactOccurrence : ExactCallTyping f q c p.call
  recursiveDeclarations : ∀ row, row ∈ p.recs ↔ WrittenRec f row
  noDuplicateRecursiveRows : p.recs.Nodup
  allEquations : ∀ e, e ∈ p.equations ↔ SourceEquation f q c e
  allIntervals : ∀ e, e ∈ p.intervals ↔ SourceInterval f q c e

/-- Fixed round-one goal. The lowerer receives the actual S1 tape, not
a typed author's input, selected candidate or safety model. This is
not the construction of the full problem or an evaluator for bodies. -/
def SurfaceS2Goal575 : Prop :=
  ∃ lower : Tape → Option TypedPrefix,
    ∀ (f : File) (q : Nat) (c : Call), SyntaxScope f → CallAt f q c →
      ∃ t p, Emit574.emit f q = some t ∧ ExactTape f q c t ∧
        lower t = some p ∧ ExactPrefix f q c t p

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2
