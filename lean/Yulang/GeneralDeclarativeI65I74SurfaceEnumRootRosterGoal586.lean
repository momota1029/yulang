import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotComplete582
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCertificates585

/-! Frozen next ordinary stage: the written enum travels through its
own authenticated physical read, not the recursive solver or guessed
legacy nominal metadata. A literal child reads every actual row for
the child role, including mismatches and duplicate matching heads. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

open RecursivePrincipal582.RootRouting584 (registryAddresses)

structure ChildRow where
  ordinal : Nat
  source : Nat
  mark : CandidateMark
  deriving DecidableEq, Repr

structure ChildRows where
  original : Receipt
  rows : List ChildRow

structure EnumRootRow where
  ordinal : Nat
  source : Nat
  offer : Offer
  child : Option ChildRows

structure EnumRouting where
  item : EnumRead
  rows : List EnumRootRow
  elected : Option Election

def rootAddress (x : EnumRootRow) : Nat × Nat := (x.ordinal,x.source)

def writtenChildRows (f : File) (childRole enumName : String) : List ChildRow :=
  (registryOrigins f).zipIdx.filterMap fun ((d,src),j) =>
    if d.roleName = childRole then
      some ⟨j,src,if d.head = .named enumName then .matched else .mismatch⟩
    else none

def electFromEnumRows (rows : List EnumRootRow) : Option Election :=
  if rows.any (fun row => match row.offer with | .unsettled => true | _ => false) then none
  else
    match rows.filterMap (fun row => match row.offer with
      | .applicable child => some (⟨row.ordinal,child⟩ : Election)
      | _ => none) with
    | [selected] => some selected
    | _ => none

/-- Independent against the authored declaration, scope and exact
readback. The emitted roster alone does not make a child real. -/
def ExactEnumRow (f : File) (q : Nat) (c : Call) (root : Nat) (p : TypedPrefix)
    (st : Stage) (v : EnumRead) (name tag : String) (x : EnumRootRow) : Prop :=
  ∃ (rg : RegistryReceipt) (d : Impl),
    st.registry[x.ordinal]? = some rg ∧ LookupImpl f x.ordinal x.source d ∧
    rg.source = x.source ∧ rg.declaration.role = key root ∧ rg.certified = true ∧
    x.offer = sourceOffer f (.inl v.enumSource) d ∧
    match d.prereq, x.child with
    | none, none => True
    | some clause, some child =>
      Original f q c child.original ∧
      child.original.parent.registryOrdinal = x.ordinal ∧ child.original.parent.source = x.source ∧
      child.original.parent.clauseSpan = clause.span ∧
      child.original.parentRole = key root ∧
      TypedWhereLink sourceClassifier f q c p child.original v name tag ∧
      child.rows = writtenChildRows f clause.value.roleName name
    | _, _ => False

/-- All original parent rows are retained. A definite positive is
exactly C570's original independent selection; absence is not
asserted to be a language error. No caller-provided where result,
typed prefix, registry, model, trace or selected body. -/
def SurfaceEnumRootRosterGoal586 : Prop :=
  ∃ route : Tape → Option EnumRouting,
    ∀ (f : File) (q root : Nat) (c : Call) (t : Tape) (rn name tag : String),
      SyntaxScope f → CallAt f q c → RootRole f c root rn →
      Emit574.emit f q = some t → c.item.value = .variant name tag →
      ∃ p st out, route t = some out ∧ Lower576.lower t = some p ∧
        Lower578.lower t = some st ∧ ExactStage f q c p st ∧
        readEnumOperand p = some out.item ∧
        WrittenItem f q c (.writtenEnum out.item.enumSource name tag) ∧
        out.item.rawOrdinal = 1 ∧ out.item.slot = itemType q ∧
        out.item.constructorKey = key out.item.enumSource ∧ p.equations[0]? = some (RootRow q) ∧
        p.equations[1]? = some (NamedItemRow q out.item.enumSource) ∧
        out.rows.map rootAddress = registryAddresses root st ∧
        (∀ x ∈ out.rows, ExactEnumRow f q c root p st out.item name tag x) ∧
        out.elected = electFromEnumRows out.rows ∧
        ∀ sel, out.elected = some sel ↔ Selects f c sel

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
