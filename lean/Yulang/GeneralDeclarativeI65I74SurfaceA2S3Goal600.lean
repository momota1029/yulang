import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRoundtrip596
import Yulang.GeneralDeclarativeI65I74SurfaceA2I116594

/-! Fixed S3 boundary: source-only declaration ingress, before selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns (Pattern Constructor Constructors)
open GeneralDeclarations (Clause Declaration Equation OutputBinder)
open S1 S1.File596

structure TypedRow where
  source : Nat
  ordinal : Nat
  span : Span
  declaration : Declaration
  deriving DecidableEq, Repr

def emit (f : File) (a : Entry) : Option TypedRow :=
  (typedDecl f a).map fun d => ⟨a.source,a.ordinal,a.span,d⟩

def typedRows (f : File) : Option (List TypedRow) :=
  (I116.authoredEntries f).mapM (emit f)

def lowerOriginal (bytes : ByteArray) : Option (List TypedRow) := do
  let f ← decodeOriginalAssociatedFile bytes
  typedRows f

def checkOriginal (bytes : ByteArray) (rows : List TypedRow) : Bool :=
  lowerOriginal bytes == some rows

def EnumAt (f : File) (name : String) (i : Nat) : Prop :=
  ∃ tag, atStmt f i = some (.enum name tag)

def RoleAt (f : File) (name : String) (i : Nat) (r : Role) : Prop :=
  atStmt f i = some (.role r) ∧ r.name = name

def WrittenHead (f : File) (i : Nat) : Head → Pattern → Prop
  | .named name,p => ∃ j, EnumAt f name j ∧ p = .app (key j) []
  | .list _,p => p = .app listKey [.var (key i)]

def WrittenPiece (f : File) (i : Nat) : TypePiece → Pattern → Prop
  | .named name,p => ∃ j, EnumAt f name j ∧ p = .app (key j) []
  | .outVar _,p => p = .var (key i + 1)

/-- The typed equation is keyed by its token start, not by earlier raw trivia. -/
def WrittenSite (f : File) (i : Nat) (s : Span) (site : Site)
    (id : Nat) (token : String) : Prop :=
  ∃ m : Mark, ExactOrigin f m ∧ m.owner = i ∧ m.ownerSpan = s ∧
    m.site = site ∧ m.span.startByte = id ∧ m.token = token

def WrittenWhere (f : File) (i : Nat) (s : Span) (d : Impl)
    (cs : List Clause) (bs : List OutputBinder) : Prop :=
  match d.whereClause with
  | none => cs = [] ∧ bs = []
  | some w =>
    ∃ k role c e,
      RoleAt f w.role k role ∧ role.out = some w.outName ∧
      cs = [c] ∧ c.role = key k ∧ c.arguments = [.var (key i)] ∧
      WrittenSite f i s .whereClause c.id (whereText w) ∧
      c.outputs = [e] ∧ e.name = labelKey w.outName ∧
      WrittenPiece f i w.expected e.rhs ∧
      WrittenSite f i s .whereRhs e.id w.expected.spell ∧
      bs = (match w.expected with
        | .named _ => []
        | .outVar _ => [⟨key i + 1,c.id,e.id⟩])

def WrittenAssociated (f : File) (i : Nat) (s : Span) (d : Impl)
    (es : List Equation) : Prop :=
  match d.output with
  | none => es = []
  | some o => ∃ e, es = [e] ∧ e.name = labelKey o.name ∧
    WrittenPiece f i o.rhs e.rhs ∧ WrittenSite f i s .implRhs e.id o.rhs.spell

def WrittenDeclaration (f : File) (i : Nat) (s : Span) (d : Impl)
    (x : Declaration) : Prop :=
  ∃ j r h, RoleAt f d.role j r ∧ r.method = d.method ∧
    r.out = d.output.map Output.name ∧ x.role = key j ∧
    x.id = key i ∧ x.head = [h] ∧ WrittenHead f i d.head h ∧
    WrittenWhere f i s d x.requirements x.outputBinders ∧
    WrittenAssociated f i s d x.associated

def constructors (f : File) : Constructors := fun n =>
  if n = listKey then some ⟨[.type],n⟩
  else if key (n - 16) = n then
    match atStmt f (n-16) with | some (.enum ..) => some ⟨[],n⟩ | _ => none
  else none

private def outputField (out : Option String) (n : Nat) : Option (Option Yulang.Roles.Term) :=
  if (out.map labelKey) = some n then some none else none

def roleCatalogue (f : File) : Yulang.Roles.RoleDecls := fun n =>
  let role := if key (n-16) = n then
    match atStmt f (n-16) with | some (.role r) => some r | _ => none
    else none
  ⟨if role.isSome then 1 else 0,outputField (role.bind Role.out),by
    intro name rhs h
    simp only [outputField] at h
    split at h <;> simp at h⟩

def WrittenRow (f : File) (i : Nat) (s : Span) (d : Impl) (row : TypedRow) : Prop :=
  row.source = i ∧ row.ordinal = I116.priorImplCount f i ∧ row.span = s ∧
    WrittenDeclaration f i s d row.declaration

/-- Exact ordered table, checked declarations and compatibility are separate
fields. Position is the number of written impls before the owner. -/
structure ExactTable (f : File) (rows : List TypedRow) : Prop where
  completeSize : rows.length = I116.priorImplCount f f.rows.length
  forward : ∀ i s d, f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt) →
    ∃ row, rows[I116.priorImplCount f i]? = some row ∧ WrittenRow f i s d row
  backward : ∀ j row, rows[j]? = some row →
    ∃ i s d, f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt) ∧
      j = I116.priorImplCount f i ∧ WrittenRow f i s d row
  checked : ∀ row ∈ rows,
    GeneralDeclarations.DeclarationChecked (constructors f) (roleCatalogue f) row.declaration
  interface : (I116.authoredEntries f).mapM (typedDecl f) = some (rows.map TypedRow.declaration)

/-- Frozen, non-conclusion-bearing premise; no certified table is input. -/
def ScopedS3OriginalDeclarationLowering600 : Prop :=
  ∀ (bytes : ByteArray) (f : File), AuthoredFile bytes f →
    ∃ rows, lowerOriginal bytes = some rows ∧ ExactTable f rows

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
