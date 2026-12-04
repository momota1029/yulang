import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Goal626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

inductive TyRhs where
  | named (name : String)
  | listProj (binder member : String)
  deriving DecidableEq, Repr

inductive MethodBody where
  | literal (text : String)
  | listCtor (name tag : String)
  deriving DecidableEq, Repr

structure RoleDecl where
  name : String
  assoc : Option (String × Option String)
  method : String
  returns : String
  defaultBody : Option (String × MethodBody)
  deriving DecidableEq, Repr

structure ImplDecl where
  role : String
  head : Head
  scope : Option (String × String)
  assoc : Option (String × TyRhs)
  methodBody : Option (String × MethodBody)
  deriving DecidableEq, Repr

inductive Decl where
  | enum (name tag : String)
  | role (d : RoleDecl)
  | implementation (d : ImplDecl)
  deriving DecidableEq, Repr

structure Document where
  decls : List Decl
  producer : Call
  consumer : Call
  deriving DecidableEq, Repr

def TyRhs.emit : TyRhs → String
  | .named n => n
  | .listProj a b => "list '" ++ a ++ "::" ++ b

def MethodBody.emit : MethodBody → String
  | .literal s => Body.emit (.string s)
  | .listCtor n t => "[" ++ n ++ "::" ++ t ++ "]"

def methodLine (m : String) (b : MethodBody) : String :=
  "    our x." ++ m ++ " u = " ++ b.emit

def scopeLine (a r : String) : String := "    where '" ++ a ++ ": " ++ r
def assocPrefix (a : String) : String := "    type " ++ a ++ " = "
def assocLine (a : String) (r : TyRhs) : String := assocPrefix a ++ r.emit

def RoleDecl.header (r : RoleDecl) : String := "role " ++ r.name ++ " 'x:"
def RoleDecl.assocLines (r : RoleDecl) : List String :=
  r.assoc.toList.map (fun (n,rhs) => match rhs with
    | none => "    type " ++ n
    | some t => assocLine n (.named t))
def RoleDecl.signature (r : RoleDecl) : String := "    our x." ++ r.method ++ ": () -> " ++ r.returns
def RoleDecl.lines (r : RoleDecl) : List String :=
  [r.header] ++ r.assocLines ++ [r.signature] ++ r.defaultBody.toList.map (fun (m,b) => methodLine m b)

def ImplDecl.header (d : ImplDecl) : String :=
  "impl " ++ d.role ++ " " ++ d.head.emit ++
    (if d.scope.isSome || d.assoc.isSome || d.methodBody.isSome then ":" else "")
def ImplDecl.scopeLines (d : ImplDecl) : List String :=
  d.scope.toList.map (fun (a,r) => scopeLine a r)
def ImplDecl.assocLines (d : ImplDecl) : List String :=
  d.assoc.toList.map (fun (n,r) => assocLine n r)
def ImplDecl.lines (d : ImplDecl) : List String :=
  [d.header] ++ d.scopeLines ++ d.assocLines ++ d.methodBody.toList.map (fun (n,b) => methodLine n b)

def Decl.emit : Decl → String
  | .enum n t => "enum " ++ n ++ " = " ++ t
  | .role r => String.intercalate "\n" r.lines
  | .implementation i => String.intercalate "\n" i.lines

def Document.emit (f : Document) : String :=
  String.intercalate "\n\n" (f.decls.map Decl.emit ++
    [String.intercalate "\n" [f.producer.emit,f.consumer.emit]]) ++ "\n"

def Document.producerAt (f : Document) : Nat := f.decls.length
def Document.consumerAt (f : Document) : Nat := f.decls.length + 1
def Document.size (f : Document) : Nat := f.decls.length + 2

def linesBytes (xs : List String) : Nat := (xs.map (fun s => s.utf8ByteSize + 1)).sum

def declOffset (f : Document) (i : Nat) : Nat :=
  ((f.decls.take i).map (fun d => d.emit.utf8ByteSize + 2)).sum

def slice (start : Nat) (text : String) : Site := ⟨start,start+text.utf8ByteSize⟩

def useOrigin (f : Document) (name : String) : Site :=
  slice (declOffset f f.producerAt + f.producer.emit.utf8ByteSize + 1 +
    ("my " ++ f.consumer.binding ++ " = ").utf8ByteSize) name

def projectionOrigin (f : Document) (i : Nat) (d : ImplDecl)
    (out a member : String) : Site :=
  slice (declOffset f i + linesBytes ([d.header] ++ d.scopeLines) +
      (assocPrefix out).utf8ByteSize) (TyRhs.emit (.listProj a member))

def scopeOrigin (f : Document) (i : Nat) (d : ImplDecl) (a role : String) : Site :=
  slice (declOffset f i + linesBytes [d.header]) (scopeLine a role)

def roleAssocOrigin (f : Document) (i : Nat) (r : RoleDecl) (m t : String) : Site :=
  slice (declOffset f i + linesBytes [r.header] + (assocPrefix m).utf8ByteSize) t

def implAssocOrigin (f : Document) (i : Nat) (d : ImplDecl) (m t : String) : Site :=
  slice (declOffset f i + linesBytes ([d.header] ++ d.scopeLines) + (assocPrefix m).utf8ByteSize) t

def roleBodyOrigin (f : Document) (i : Nat) (r : RoleDecl) (m : String) (b : MethodBody) : Site :=
  slice (declOffset f i + linesBytes ([r.header] ++ r.assocLines ++ [r.signature]) +
     ("    our x." ++ m ++ " u = ").utf8ByteSize) b.emit

def implBodyOrigin (f : Document) (i : Nat) (d : ImplDecl) (m : String) (b : MethodBody) : Site :=
  slice (declOffset f i + linesBytes ([d.header] ++ d.scopeLines ++ d.assocLines) +
     ("    our x." ++ m ++ " u = ").utf8ByteSize) b.emit

def parseTy (s : String) : Option TyRhs :=
  if s.startsWith "list '" then do
    let (a,b) ← split2 (← unframe s "list '" "") "::"
    return .listProj (← ident a) (← ident b)
  else do return .named (← ident s)

def parseMethodBody (s : String) : Option MethodBody :=
  if s.startsWith "[" then do
    let (a,b) ← split2 (← unframe s "[" "]") "::"
    return .listCtor (← ident a) (← ident b)
  else do
    let .string s ← parseBody s | none
    return .literal s

def parseMethod (s : String) : Option (String × MethodBody) := do
  let (n,b) ← splitFirst (← unframe s "    our x." "") " u = "
  return (← ident n,← parseMethodBody b)

def parseScope (s : String) : Option (String × String) := do
  let (a,r) ← split2 (← unframe s "    where '" "") ": "
  return (← ident a,← ident r)

def parseAssoc (s : String) : Option (String × TyRhs) := do
  let (a,v) ← split2 (← unframe s "    type " "") " = "
  return (← ident a,← parseTy v)

def parseRoleAssoc (s : String) : Option (String × Option String) := do
  let r ← unframe s "    type " ""
  match splitAll r " = " with
  | [a] => return (← ident a,none)
  | [a,t] => return (← ident a,some (← ident t))
  | _ => none

def optionalLine {α : Type} (start : String) (parse : String → Option α)
    (xs : List String) : Option (Option α × List String) :=
  match xs with
  | [] => some (none,[])
  | x::xs => if x.startsWith start then do return (some (← parse x),xs) else some (none,x::xs)

def parseNewRole (header : String) (xs : List String) : Option RoleDecl := do
  let roleName ← ident (← unframe header "role " " 'x:")
  let (assoc,tail) ← optionalLine "    type " parseRoleAssoc xs
  let sig::rest := tail | none
  let (m,t) ← split2 (← unframe sig "    our x." "") ": () -> "
  let (b,endLines) ← optionalLine "    our x." parseMethod rest
  if !endLines.isEmpty then none else
    return ⟨roleName,assoc,← ident m,← ident t,b⟩

def parseNewImpl (header : String) (xs : List String) : Option ImplDecl := do
  let own ← unframe header "impl " (if xs.isEmpty then "" else ":")
  let (name,rawHead) ← splitFirst own " "
  let head ← parseHead rawHead
  let (scope,a) ← optionalLine "    where '" parseScope xs
  let (assoc,b) ← optionalLine "    type " parseAssoc a
  let (methodBody,tail) ← optionalLine "    our x." parseMethod b
  if !tail.isEmpty then none else return ⟨← ident name,head,scope,assoc,methodBody⟩

def parseDecl (s : String) : Option Decl := do
  let h::xs := splitAll s "\n" | none
  if h.startsWith "role " then return .role (← parseNewRole h xs)
  else if h.startsWith "impl " then return .implementation (← parseNewImpl h xs)
  else if h.startsWith "enum " && xs.isEmpty then
    let (n,t) ← split2 (← unframe h "enum " "") " = "
    return .enum (← ident n) (← ident t)
  else none

def decode (bytes : ByteArray) : Option Document := do
  let s ← String.fromUTF8? bytes
  let body ← unframe s "" "\n"
  let calls::reversed := (splitAll body "\n\n").reverse | none
  let decls ← reversed.reverse.mapM parseDecl
  let [a,b] := splitAll calls "\n" | none
  let .call producer ← parseCall a | none
  let .call consumer ← parseCall b | none
  let f : Document := ⟨decls,producer,consumer⟩
  if f.emit == s then some f else none

def TyRhs.lexical : TyRhs → Bool
  | .named n => identifier n
  | .listProj a b => names [a,b]

def MethodBody.lexical : MethodBody → Bool
  | .literal v => v.toList.all (fun c => c != '"' && c != '\\' && c != '\n')
  | .listCtor a b => names [a,b]

def RoleDecl.lexical (r : RoleDecl) : Bool :=
  names [r.name,r.method,r.returns] &&
    (r.assoc.elim true (fun (n,a) => identifier n && a.elim true identifier)) &&
    (r.defaultBody.elim true (fun (n,b) => identifier n && b.lexical))

def ImplDecl.lexical (d : ImplDecl) : Bool :=
  names [d.role,match d.head with | .named x | .listVar x => x] &&
    (d.scope.elim true (fun (a,b) => names [a,b])) &&
    (d.assoc.elim true (fun (a,b) => identifier a && b.lexical)) &&
    (d.methodBody.elim true (fun (m,b) => identifier m && b.lexical))

def Decl.lexical : Decl → Bool
  | .enum n t => names [n,t]
  | .role r => r.lexical
  | .implementation d => d.lexical

def Canonical (bytes : ByteArray) (q : Nat) (f : Document) : Prop :=
  bytes = f.emit.toUTF8 ∧ q = f.consumerAt ∧ f.decls.all Decl.lexical = true ∧
    (Row.call f.producer).lexical = true ∧ (Row.call f.consumer).lexical = true

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
