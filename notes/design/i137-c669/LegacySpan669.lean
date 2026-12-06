import Lean

/- Exact frozen C651 span reader, in a separate namespace. -/
namespace Dots.I137.C669.Archived651

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:17-20
inductive Body where
  | string (literal : String)
  | ctor (name tag : String)
  deriving DecidableEq, Repr

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:71-73
def Body.emit : Body → String
  | .string b => "\"" ++ b ++ "\""
  | .ctor n t => n ++ "::" ++ t

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:108-150
def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | x :: xs => (x.toNat < 128) && x.isAlpha &&
      xs.all (fun c => (c.toNat < 128) && (c.isAlphanum || c == '_'))

def ident (s : String) : Option String := if identifier s then some s else none

def stripListPrefix (p : List Char) (s : List Char) : Option (List Char) :=
  if s.take p.length == p then some (s.drop p.length) else none

def unframe (s l r : String) : Option String := do
  let chars ← stripListPrefix l.toList s.toList
  let body ← stripListPrefix r.toList.reverse chars.reverse
  return String.ofList body.reverse

def divide : Nat → List Char → List Char → List Char → List (List Char)
  | 0, _, rem, rev => [rev.reverse ++ rem]
  | fuel+1, sep, rem, rev =>
      match rem with
      | [] => [rev.reverse]
      | c :: rest =>
          if rem.take sep.length == sep then
            rev.reverse :: divide fuel sep (rem.drop sep.length) []
          else divide fuel sep rest (c :: rev)

/-- Split on a nonempty separator. A kernel-reducible list scanner
avoids reliance on the host implementation to compute source checks. -/
def splitAll (s sep : String) : List String :=
  let a := s.toList
  (divide a.length sep.toList a []).map String.ofList

def split2 (s sep : String) : Option (String × String) :=
  match splitAll s sep with
  | [a,b] => some (a,b)
  | _ => none

/-- Unlike a general two-part split, preserve separators inside the
literal implementation body. -/
def splitFirst (s sep : String) : Option (String × String) :=
  match splitAll s sep with
  | a :: b :: rest => some (a,String.intercalate sep (b :: rest))
  | _ => none

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:156-162
def parseBody (s : String) : Option Body :=
  match unframe s "\"" "\"" with
  | some lit => if lit.toList.all (fun c => c != '\"' && c != '\\' && c != '\n') then
      some (.string lit) else none
  | none => do
      let (a,b) ← split2 s "::"
      return .ctor (← ident a) (← ident b)

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiSource631.lean:7-37
inductive WrittenArg where
  | atom (nominal tag : String)
  | direct (callee name : String)
  | listed (callee name : String)
  | record (label callee name : String)
  deriving DecidableEq, Repr

def WrittenArg.emit : WrittenArg → String
  | .atom n tag => n ++ "::" ++ tag
  | .direct c n => c ++ " " ++ n
  | .listed c n => "[" ++ c ++ " " ++ n ++ "]"
  | .record l c n => "{" ++ l ++ ": " ++ c ++ " " ++ n ++ "}"

def parseCallNames (s : String) : Option (String × String) := do
  let (n,a) ← split2 s " "
  return (← ident n,← ident a)

def parseArg (s : String) : Option WrittenArg := do
  if s.startsWith "[" then
    let (c,n) ← parseCallNames (← unframe s "[" "]")
    some (.listed c n)
  else if s.startsWith "{" then
    let (field,val) ← split2 (← unframe s "{" "}") ": "
    let (c,n) ← parseCallNames val
    some (.record (← ident field) c n)
  else if s.contains ':' then
    let (n,t) ← split2 s "::"
    some (.atom (← ident n) (← ident t))
  else
    let (n,t) ← parseCallNames s
    some (.direct n t)

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643.lean:12-16
structure FieldLit where
  field : String
  binder : String
  body : String
  deriving DecidableEq, Repr

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643.lean:30-35
structure NomLit where
  owner : String
  label : String
  inputEnum : String
  tag : String
  deriving DecidableEq, Repr

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643.lean:42-43
def FieldLit.emit (t : FieldLit) : String :=
  "{" ++ t.field ++ ": \\" ++ t.binder ++ " -> " ++ (Body.string t.body).emit ++ "}"

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643.lean:55-65
def NomLit.emit (v : NomLit) : String :=
  v.owner ++ " { " ++ v.label ++ ": " ++ v.inputEnum ++ "::" ++ v.tag ++ " }"

def readString (s : String) : Option String := do
  let .string lit ← parseBody s | none
  return lit

def readField (s : String) : Option FieldLit := do
  let (l,r) ← splitFirst (← unframe s "{" "}") ": \\"
  let (arg,bs) ← splitFirst r " -> "
  return ⟨← ident l, ← ident arg, ← readString bs⟩

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643.lean:84-88
def readNom (s : String) : Option NomLit := do
  let (n,rest) ← splitFirst (← unframe s "" " }") " { "
  let (l,val) ← splitFirst rest ": "
  let (a,t) ← splitFirst val "::"
  return ⟨← ident n, ← ident l, ← ident a, ← ident t⟩

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643.lean:100-104
def readCallLine (s : String) : Option (String × String × String × WrittenArg) := do
  let (n,rt) ← splitFirst (← unframe s "my " ")") " = ("
  let (a,rs) ← splitFirst rt ")."
  let (m,b) ← splitFirst rs " ("
  return (← ident n,a,← ident m,← parseArg b)

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.lean:8-10
structure OriginalFile where
  path : String
  bytes : ByteArray

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.lean:20-25
structure FileSite where
  path : String
  row : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Syntax651.lean:6-30
def canonicalPart (s : String) (read : String → Option α) (emit : α → String) : Bool :=
  (read s).any (fun x => emit x == s)

def ReceiverWritten (s : String) : Prop :=
  (∃ a, parseArg s = some a ∧ a.emit = s) ∨
  (∃ a, readField s = some a ∧ a.emit = s) ∨
  (∃ a, readNom s = some a ∧ a.emit = s)

def canonicalReceiver (s : String) : Bool :=
  canonicalPart s parseArg WrittenArg.emit ||
  canonicalPart s readField FieldLit.emit ||
  canonicalPart s readNom NomLit.emit

def writtenLine (binding receiver method : String) (arg : WrittenArg) : String :=
  "my " ++ binding ++ " = (" ++ receiver ++ ")." ++ method ++ " (" ++ arg.emit ++ ")"

/-- A lexical method call, not a successful interpretation of that call. -/
def ConsumerLineWritten (line : String) : Prop :=
  ∃ binding receiver method arg,
    readCallLine line = some (binding,receiver,method,arg) ∧
    writtenLine binding receiver method arg = line ∧ ReceiverWritten receiver

def readsConsumerLine (line : String) : Bool :=
  (readCallLine line).any fun (binding,receiver,method,arg) =>
    writtenLine binding receiver method arg == line && canonicalReceiver receiver

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Syntax651.lean:38-46
def readOccurrence (files : List OriginalFile) (site : FileSite) : Bool :=
  match files.filter (fun f => f.path == site.path) with
  | [f] =>
    if site.lo < site.hi ∧ site.hi ≤ f.bytes.size then
      let bytes := f.bytes.extract site.lo site.hi
      (String.fromUTF8? bytes).any fun line =>
        decide (line.toUTF8 = bytes) && readsConsumerLine line
    else false
  | _ => false

end Dots.I137.C669.Archived651
