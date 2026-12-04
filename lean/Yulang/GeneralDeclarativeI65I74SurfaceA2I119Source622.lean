import Lean

/-! C622: literal, ground ordinary source, with one use of a bound
associated result. No signed lane or new surface keyword. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

inductive Head where
  | named (name : String)
  | listVar (binder : String)
  deriving DecidableEq, Repr

inductive Rhs where
  | named (name : String)
  | outVar (var : String)
  deriving DecidableEq, Repr

inductive Body where
  | string (literal : String)
  | ctor (name tag : String)
  deriving DecidableEq, Repr

structure Clause where
  binder : String
  role : String
  outName : String
  expectation : Rhs
  deriving DecidableEq, Repr

structure Role where
  name : String
  assoc : Option String
  method : String
  returns : String
  deriving DecidableEq, Repr

structure Imp where
  role : String
  head : Head
  children : List Clause
  output : Option (String × Rhs)
  method : String
  body : Body
  deriving DecidableEq, Repr

inductive Receiver where
  | singleton (name tag : String)
  | bound (name : String)
  deriving DecidableEq, Repr

structure Call where
  binding : String
  receiver : Receiver
  method : String
  deriving DecidableEq, Repr

inductive Row where
  | enum (name tag : String)
  | role (r : Role)
  | impl (i : Imp)
  | call (c : Call)
  deriving DecidableEq, Repr

def Head.emit : Head → String
  | .named n => n
  | .listVar b => "(list '" ++ b ++ ")"

def Rhs.emit : Rhs → String
  | .named n => n
  | .outVar b => "'" ++ b

def Body.emit : Body → String
  | .string b => "\"" ++ b ++ "\""
  | .ctor n t => n ++ "::" ++ t

def Clause.emit (c : Clause) : String :=
  "    where '" ++ c.binder ++ ": " ++ c.role ++ "(" ++ c.outName ++ " = " ++
    c.expectation.emit ++ ")"

def Role.emit (r : Role) : String :=
  "role " ++ r.name ++ " 'x:\n" ++
    (r.assoc.elim "" fun a => "    type " ++ a ++ "\n") ++
    "    our x." ++ r.method ++ ": () -> " ++ r.returns

def Imp.emit (d : Imp) : String :=
  "impl " ++ d.role ++ " " ++ d.head.emit ++ ":\n" ++
    String.join (d.children.map fun c => c.emit ++ "\n") ++
    (d.output.elim "" fun (a,r) => "    type " ++ a ++ " = " ++ r.emit ++ "\n") ++
    "    our x." ++ d.method ++ " u = " ++ d.body.emit

def Receiver.emit : Receiver → String
  | .singleton n t => "[" ++ n ++ "::" ++ t ++ "]"
  | .bound n => n

def Call.emit (c : Call) : String :=
  "my " ++ c.binding ++ " = " ++ c.receiver.emit ++ "." ++ c.method ++ " ()"

def Row.emit : Row → String
  | .enum n t => "enum " ++ n ++ " = " ++ t
  | .role r => r.emit
  | .impl d => d.emit
  | .call c => c.emit

abbrev File := List Row

def serialize (f : File) : ByteArray :=
  (String.intercalate "\n\n" (f.map Row.emit) ++ "\n").toUTF8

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

def parseRhs (s : String) : Option Rhs :=
  if s.startsWith "'" then do return .outVar (← ident (s.drop 1).toString)
  else do return .named (← ident s)

def parseBody (s : String) : Option Body :=
  match unframe s "\"" "\"" with
  | some lit => if lit.toList.all (fun c => c != '\"' && c != '\\' && c != '\n') then
      some (.string lit) else none
  | none => do
      let (a,b) ← split2 s "::"
      return .ctor (← ident a) (← ident b)

def parseClause (s : String) : Option Clause := do
  let s ← unframe s "    where '" ")"
  let (x,s) ← split2 s ": "
  let (r,s) ← split2 s "("
  let (o,e) ← split2 s " = "
  return ⟨← ident x, ← ident r, ← ident o, ← parseRhs e⟩

def parseRole (h : String) (ls : List String) : Option Row := do
  let n ← ident (← unframe h "role " " 'x:")
  let (o,m) ← match ls with
    | [m] => some (none,m)
    | [a,m] => do
        let a ← ident (← unframe a "    type " "")
        some (some a,m)
    | _ => none
  let (m,v) ← split2 (← unframe m "    our x." "") ": () -> "
  return .role ⟨n,o,← ident m,← ident v⟩

def parseHead (s : String) : Option Head :=
  match unframe s "(list '" ")" with
  | some v => do return .listVar (← ident v)
  | none => do return .named (← ident s)

def parseImpl (h : String) (ls : List String) : Option Row := do
  let h ← unframe h "impl " ":"
  let r ← ident ((splitAll h " ").headD "")
  let head ← parseHead (← unframe h (r ++ " ") "")
  let ws := ls.takeWhile (·.startsWith "    where ")
  if ws.length > 2 then none else
    let cs ← ws.mapM parseClause
    let (o,m) ← match ls.drop ws.length with
      | [m] => some (none,m)
      | [a,m] => do
          let (k,v) ← split2 (← unframe a "    type " "") " = "
          some (some (← ident k,← parseRhs v),m)
      | _ => none
    let (m,b) ← splitFirst (← unframe m "    our x." "") " u = "
    return .impl ⟨r,head,cs,o,← ident m,← parseBody b⟩

def parseReceiver (s : String) : Option Receiver :=
  match unframe s "[" "]" with
  | some v => do
    let (n,t) ← split2 v "::"
    return .singleton (← ident n) (← ident t)
  | none => do return .bound (← ident s)

def parseCall (s : String) : Option Row := do
  let (n,r) ← split2 (← unframe s "my " " ()") " = "
  let (a,m) ← split2 r "."
  return .call ⟨← ident n,← parseReceiver a,← ident m⟩

def parseBlock (s : String) : Option (List Row) := do
  match splitAll s "\n" with
  | [] => none
  | h :: ls =>
    if h.startsWith "role " then return [← parseRole h ls]
    else if h.startsWith "impl " then return [← parseImpl h ls]
    else if h.startsWith "enum " && ls.isEmpty then
      let (n,t) ← split2 (← unframe h "enum " "") " = "
      return [.enum (← ident n) (← ident t)]
    else if h.startsWith "my " then (h :: ls).mapM parseCall else none

/-- The final two calls share a source block. Older rows keep one blank
line between declarations, in the canonical source format. -/
def sourceText (f : File) : String :=
  let last := (f.reverse.take 2).reverse
  let first := f.take (f.length - 2)
  String.intercalate "\n\n" (first.map Row.emit ++ [String.intercalate "\n" (last.map Row.emit)]) ++ "\n"

def decode (bytes : ByteArray) : Option File := do
  let s ← String.fromUTF8? bytes
  let b ← unframe s "" "\n"
  let data ← (splitAll b "\n\n").mapM parseBlock
  let f := data.flatten
  if sourceText f == s then some f else none

/-- UTF-8 source byte offset of the first byte of the given declaration.
The last call has the actual one-LF separator. -/
def rowOffset (f : File) (i : Nat) : Nat :=
  ((f.take i).map (fun r => r.emit.utf8ByteSize + 2)).sum -
    (if i + 1 = f.length then 1 else 0)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
