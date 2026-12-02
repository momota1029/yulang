import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOperand579

/-! I-111 S3c, frozen boundary. The source typing catalogue below is
not the legacy interpretation and cannot authorize old compilation,
select a role candidate, or supply SourceLedger. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open GeneralDeclarationPatterns (ParameterKind)

inductive TypeClass
  | standardList
  | writtenNullaryEnum (owner : Nat) (name tag : String)
  deriving DecidableEq, Repr

def TypeClass.parameters : TypeClass → List ParameterKind
  | .standardList => [.type]
  | .writtenNullaryEnum .. => []

/-- Independent judgement on original source positions. The standard
list is not read from an arbitrary user declaration. A written enum
requires the original name, variant tag and absolute statement. -/
inductive WrittenTypeClass (f : File) : Nat → TypeClass → Prop
  | list : WrittenTypeClass f listKey .standardList
  | enum {i : Nat} {n tag : String} :
      EnumAt f i n tag → WrittenTypeClass f (key i) (.writtenNullaryEnum i n tag)

def Classifier := File → Nat → Option TypeClass

/-- Exactly the two typed source positions on this single-item list
receiver. The physical ordinal where the value was authored remains
available. Neither a numeric alias nor a lookalike later equation is
authority for an enum at ordinal one. -/
structure TypedWhereLink (look : Classifier) (f : File) (q : Nat) (c : Call)
    (p : TypedPrefix) (x : Receipt) (r : EnumRead) (name tag : String) : Prop where
  sourceItem : WrittenItem f q c (.writtenEnum r.enumSource name tag)
  parentConstructor : p.call.listCtor = listKey
  parentType : look f p.call.listCtor = some .standardList
  enumConstructor : r.constructorKey = key r.enumSource
  enumType : look f r.constructorKey = some (.writtenNullaryEnum r.enumSource name tag)
  distinctConstructors : p.call.listCtor ≠ r.constructorKey
  parentLocation : p.equations[0]? = some (RootRow q)
  itemLocation : p.equations[1]? = some (NamedItemRow q r.enumSource)
  itemOrdinal : r.rawOrdinal = 1
  sameSlot : x.pointSlot = r.slot ∧ r.slot = itemType q

/-- Frozen C581. Existence of one source classifier correct for every
file/key/answer, and compatible with the real original readers in
every enum-bearing where occurrence in the I-111 grammar. The extra
premises are syntactic source membership and a written enum spelling,
not satisfaction or solver output. -/
def SurfaceSourceTypedSnapshotGoal581 : Prop :=
  ∃ look : Classifier,
    (∀ f k cl, look f k = some cl ↔ WrittenTypeClass f k cl) ∧
    ∀ (f : File) (q : Nat) (c : Call) (x : Receipt) (name tag : String),
      SyntaxScope f → CallAt f q c → Original f q c x →
      c.item.value = .variant name tag →
      ∃ t p s xs r,
        Emit574.emit f q = some t ∧ ExactTape f q c t ∧
        Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
        Lower578.lower t = some s ∧ ExactStage f q c p s ∧
        atStages p s = some xs ∧ x ∈ xs ∧
        readEnumOperand p = some r ∧ TypedWhereLink look f q c p x r name tag

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
