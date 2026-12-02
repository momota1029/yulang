import Yulang.GeneralDeclarativeI65I74SurfaceA1Goal570

/-! Located literal syntax for I-115 option 2. The additional field is an
output; it is not an input pattern or a precomputed typed/model result. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594

open SurfaceA1Goal570 (Span Located Head Operand word quoted spelling operandText)

inductive TypePiece where
  | named (n : String)
  | outVar (n : String)
  deriving DecidableEq, Repr

def TypePiece.spell : TypePiece → String
  | .named n => n
  | .outVar n => "'" ++ n

structure Role where
  name : String
  binder : String
  receiver : String
  method : String
  out : Option String
  deriving DecidableEq, Repr

structure Where where
  inputBinder : String
  role : String
  outName : String
  expected : TypePiece
  deriving DecidableEq, Repr

structure Output where
  name : String
  rhs : TypePiece
  deriving DecidableEq, Repr

structure Impl where
  role : String
  head : Head
  whereClause : Option Where
  output : Option Output
  receiver : String
  method : String
  arg : String
  body : String
  deriving DecidableEq, Repr

structure Rec where
  name : String
  param : String
  field : String
  callee : String
  arg : String
  deriving DecidableEq, Repr

structure Call where
  binding : String
  operand : Operand
  method : String
  deriving DecidableEq, Repr

inductive Stmt where
  | enum (name tag : String)
  | role (d : Role)
  | impl (d : Impl)
  | recursive (d : Rec)
  | call (d : Call)
  deriving DecidableEq, Repr

structure File where
  text : String
  rows : List (Located Stmt)

def whereText (w : Where) : String :=
  "where '" ++ w.inputBinder ++ ": " ++ w.role ++ "(" ++ w.outName ++ " = " ++
    w.expected.spell ++ ")"

def outputText (w : Output) : String := "type " ++ w.name ++ " = " ++ w.rhs.spell

def implLead (d : Impl) : String := "impl " ++ d.role ++ " " ++ spelling d.head ++ ":\n    "
def implWherePrefix (d : Impl) : String :=
  match d.whereClause with | none => "" | some w => whereText w ++ "\n    "
def implOutPrefix (d : Impl) : String :=
  match d.output with | none => "" | some o => outputText o ++ "\n    "
def bodyLead (d : Impl) : String := "our " ++ d.receiver ++ "." ++ d.method ++ " " ++ d.arg ++ " = "

def Stmt.spell : Stmt → String
  | .enum n t => "enum " ++ n ++ " = " ++ t
  | .role r => "role " ++ r.name ++ " '" ++ r.binder ++ ":\n    " ++
      (match r.out with | none => "" | some s => "type " ++ s ++ "\n    ") ++
      "our " ++ r.receiver ++ "." ++ r.method ++ ": () -> str"
  | .impl d => implLead d ++ implWherePrefix d ++ implOutPrefix d ++ bodyLead d ++ quoted d.body
  | .recursive r => "my " ++ r.name ++ "(" ++ r.param ++ ": int) = {" ++ r.field ++
      ": " ++ r.callee ++ " " ++ r.arg ++ "}"
  | .call c => "my " ++ c.binding ++ " = [" ++ operandText c.operand ++ "]." ++ c.method ++ " ()"

def spanAt (top : Span) (lead token : String) : Span :=
  let start := top.startByte + lead.utf8ByteSize
  ⟨start,start + token.utf8ByteSize⟩

def Call.span (c : Call) (s : Span) : Span :=
  spanAt s ("my " ++ c.binding ++ " = ") ("[" ++ operandText c.operand ++ "]." ++ c.method ++ " ()")

def Impl.whereSpan (d : Impl) (s : Span) : Option Span :=
  d.whereClause.map fun w => spanAt s (implLead d) (whereText w)

def Impl.outputSpan (d : Impl) (s : Span) : Option Span :=
  d.output.map fun w => spanAt s (implLead d ++ implWherePrefix d) (outputText w)

def Impl.rhsSpan (d : Impl) (s : Span) : Span :=
  spanAt s (implLead d ++ implWherePrefix d ++ implOutPrefix d ++ bodyLead d) (quoted d.body)

def atStmt (f : File) (i : Nat) : Option Stmt := (f.rows[i]?).map Located.value

def CallAt (f : File) (i : Nat) (c : Call) : Prop := atStmt f i = some (.call c)

instance (f : File) (i : Nat) (c : Call) : Decidable (CallAt f i c) := by
  unfold CallAt
  infer_instance

def enumNames (f : File) : List String :=
  f.rows.filterMap fun q => match q.value with | .enum n _ => some n | _ => none

def roles (f : File) : List Role :=
  f.rows.filterMap fun q => match q.value with | .role d => some d | _ => none

def recs (f : File) : List Rec :=
  f.rows.filterMap fun q => match q.value with | .recursive r => some r | _ => none

def valueNames (f : File) : List String :=
  f.rows.filterMap fun q => match q.value with
  | .recursive r => some r.name
  | .call c => some c.binding
  | _ => none

def hasEnum (f : File) (n t : String) : Bool :=
  f.rows.any fun r => r.value == .enum n t

def validClosed (f : File) (t : TypePiece) : Bool :=
  match t with | .named n => (enumNames f).contains n | .outVar _ => false

def permittedBinder (d : Impl) (v : String) : Bool :=
  match d.whereClause with | some w => w.expected == .outVar v | none => false

def scopeRole (r : Role) : Bool :=
  word r.name && word r.binder && word r.receiver && word r.method &&
    (match r.out with | none => true | some s => s == "out")

def scopedWhere (f : File) (d : Impl) (w : Where) : Bool :=
  (match d.head with
    | .named _ => false
    | .list v => w.inputBinder == v &&
      (match w.expected with
        | .outVar r => word r && r != v
        | t => validClosed f t)) &&
  w.outName == "out" && (roles f).any (fun r => r.name == w.role && r.out == some w.outName)

def scopedImpl (f : File) (d : Impl) : Bool :=
  word d.receiver && word d.arg && d.receiver != d.arg &&
  d.body.toList.all (fun x => x != '"' && x != '\\' && x != '\n' && x != '\r') &&
  (roles f).any (fun r => r.name == d.role && r.method == d.method &&
    r.out == d.output.map Output.name) &&
  (match d.head with | .named n => (enumNames f).contains n | .list v => word v) &&
  (match d.whereClause with | none => true | some w => scopedWhere f d w) &&
  (match d.output with
    | none => d.whereClause.isNone
    | some o => o.name == "out" && match o.rhs with
      | .named n => (enumNames f).contains n
      | .outVar v => permittedBinder d v)

def earlierRec (f : File) (q : Nat) (n : String) : Bool :=
  (f.rows.take q).any fun r => match r.value with | .recursive s => s.name == n | _ => false

def scopedStmt (f : File) (i : Nat) : Stmt → Bool
  | .enum n t => word n && word t
  | .role r => scopeRole r
  | .impl d => scopedImpl f d
  | .recursive r => word r.name && word r.param && word r.field && r.name != r.param &&
      r.callee == r.name && r.arg == r.param
  | .call c => word c.binding && word c.method &&
      (roles f).any (fun r => r.method == c.method) &&
      (match c.operand with | .variant n t => hasEnum f n t | .recCall n _ => earlierRec f i n)

/-- The canonical file spelling has an exact two-newline separator
between statements and one trailing newline. Reconstruction makes
text coverage explicit, without running an arbitrary CST parser. -/
def document (ss : List Stmt) : String :=
  String.intercalate "\n\n" (ss.map Stmt.spell) ++ "\n"

def readPositions : Nat → List (Located Stmt) → Bool
  | _, [] => true
  | n, a::as =>
      let stop := n + a.value.spell.utf8ByteSize
      a.span.startByte == n && a.span.endByte == stop &&
        readPositions (stop+2) as

def rowsRead (text : String) (ss : List (Located Stmt)) : Bool :=
  (text == document (ss.map Located.value)) && readPositions 0 ss

def grammarCheck (f : File) : Bool :=
  decide ((enumNames f).Nodup ∧ ((roles f).map Role.name).Nodup ∧ (valueNames f).Nodup) &&
    f.rows.zipIdx.all (fun (s,i) => scopedStmt f i s.value)

/-- Only lexical, byte, arity and binding checks. Output comparisons,
K2 and winner declarations are deliberately not part of this domain. -/
def scopeCheck (f : File) : Bool := rowsRead f.text f.rows && grammarCheck f

def SyntaxScope (f : File) : Prop := scopeCheck f = true

instance (f : File) : Decidable (SyntaxScope f) := by
  unfold SyntaxScope
  infer_instance

/-- Fixed grammar positions for finite examples. Correctness is proved
for the resulting concrete source, not assumed in the final goal. -/
def makeRows : Nat → List Stmt → List (Located Stmt)
  | _, [] => []
  | n, s :: ss =>
      let m := n+s.spell.utf8ByteSize
      ⟨⟨n,m⟩,s⟩ :: makeRows (m+2) ss

def fileOf (ss : List Stmt) : File := ⟨document ss,makeRows 0 ss⟩

theorem readPositions_of_locating (n : Nat) (ss : List Stmt) :
    readPositions n (makeRows n ss) = true := by
  induction ss generalizing n with
  | nil => rfl
  | cons s ss ih => simp [makeRows,readPositions,ih]

theorem locating_preserves_every_statement (n : Nat) (ss : List Stmt) :
    (makeRows n ss).map Located.value = ss := by
  induction ss generalizing n with
  | nil => rfl
  | cons s ss ih => simp [makeRows,ih]

theorem syntaxScope_fileOf_iff_grammar (ss : List Stmt) :
    SyntaxScope (fileOf ss) ↔ grammarCheck (fileOf ss) = true := by
  simp [SyntaxScope,scopeCheck,rowsRead,fileOf,readPositions_of_locating,
    locating_preserves_every_statement]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
