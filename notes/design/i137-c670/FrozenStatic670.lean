import Lean

/- Projected C651 dependency closure; original namespaces retained. -/

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:7-103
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

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:108-169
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

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Source622.lean:182-185
def parseHead (s : String) : Option Head :=
  match unframe s "(list '" ")" with
  | some v => do return .listVar (← ident v)
  | none => do return .named (← ident s)
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I122Source628.lean:5-35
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

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I122Source628.lean:43-56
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

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I122Source628.lean:90-90
def linesBytes (xs : List String) : Nat := (xs.map (fun s => s.utf8ByteSize + 1)).sum

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I122Source628.lean:123-187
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
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I123Source629.lean:6-70
inductive Rhs629 where
  | ordinary (rhs : Rhs)
  | project (binder member : String)
  deriving DecidableEq, Repr

def Rhs629.emit : Rhs629 → String
  | .ordinary r => r.emit
  | .project b m => I122.TyRhs.emit (.listProj b m)

structure Scope where
  binder : String
  role : String
  named : Option (String × Rhs)
  deriving DecidableEq, Repr

def Scope.emit (s : Scope) : String :=
  match s.named with
  | none => I122.scopeLine s.binder s.role
  | some (n,r) => Clause.emit ⟨s.binder,s.role,n,r⟩

structure Role629 where
  name : String
  types : List (String × Option String)
  method : String
  returns : String
  defaultBody : Option (String × Body)
  deriving DecidableEq, Repr

structure Impl629 where
  role : String
  head : Head
  scopes : List Scope
  outputs : List (String × Rhs629)
  body : Option (String × Body)
  deriving DecidableEq, Repr

inductive Decl629 where
  | enum (name tag : String)
  | role (r : Role629)
  | impl (d : Impl629)
  deriving DecidableEq, Repr

def typeLine (p : String × Option String) : String :=
  "    type " ++ p.1 ++ p.2.elim "" (fun x => " = " ++ x)

def outLine (p : String × Rhs629) : String := I122.assocPrefix p.1 ++ p.2.emit
def bodyPrefix (m : String) : String := "    our x." ++ m ++ " u = "
def bodyLine (p : String × Body) : String := bodyPrefix p.1 ++ p.2.emit

def Role629.header (r : Role629) : String := "role " ++ r.name ++ " 'x:"
def Role629.signature (r : Role629) : String := "    our x." ++ r.method ++ ": () -> " ++ r.returns
def Role629.lines (r : Role629) : List String :=
  [r.header] ++ r.types.map typeLine ++ [r.signature] ++ r.defaultBody.toList.map bodyLine

def Impl629.header (d : Impl629) : String :=
  "impl " ++ d.role ++ " " ++ d.head.emit ++
    (if d.scopes.isEmpty && d.outputs.isEmpty && d.body.isNone then "" else ":")
def Impl629.lines (d : Impl629) : List String :=
  [d.header] ++ d.scopes.map Scope.emit ++ d.outputs.map outLine ++ d.body.toList.map bodyLine

def Decl629.emit : Decl629 → String
  | .enum n t => Row.emit (.enum n t)
  | .role r => String.intercalate "\n" r.lines
  | .impl d => String.intercalate "\n" d.lines


-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I123Source629.lean:109-162
def parseScope629 (s : String) : Option Scope :=
  if s.contains '(' then do
    let c ← parseClause s
    return ⟨c.binder,c.role,some (c.outName,c.expectation)⟩
  else do
    let (b,r) ← I122.parseScope s
    return ⟨b,r,none⟩

def parseOut (s : String) : Option (String × Rhs629) := do
  let (n,x) ← split2 (← unframe s "    type " "") " = "
  let n ← ident n
  let rhs ← if x.startsWith "list '" then do
      let .listProj b m ← I122.parseTy x | none
      some (Rhs629.project b m)
    else (parseRhs x).map Rhs629.ordinary
  return (n,rhs)

def parseBody629 (s : String) : Option (String × Body) := do
  let (n,x) ← splitFirst (← unframe s "    our x." "") " u = "
  return (← ident n,← parseBody x)

def parseRole629 (h : String) (xs : List String) : Option Role629 := do
  let n ← ident (← unframe h "role " " 'x:")
  let ts := xs.takeWhile (·.startsWith "    type ")
  let tos ← ts.mapM I122.parseRoleAssoc
  let a::b := xs.drop ts.length | none
  let (m,t) ← split2 (← unframe a "    our x." "") ": () -> "
  let body ← match b with
    | [] => some none
    | [s] => (parseBody629 s).map some
    | _ => none
  return ⟨n,tos,← ident m,← ident t,body⟩

def parseImpl629 (h : String) (xs : List String) : Option Impl629 := do
  let (r,hea) ← splitFirst (← unframe h "impl " (if xs.isEmpty then "" else ":")) " "
  let r ← ident r
  let head ← parseHead hea
  let (ls,after) := (xs.takeWhile (·.startsWith "    where "),xs.dropWhile (·.startsWith "    where "))
  let scopes ← ls.mapM parseScope629
  let (os,tail) := (after.takeWhile (·.startsWith "    type "),after.dropWhile (·.startsWith "    type "))
  let outs ← os.mapM parseOut
  let body ← match tail with
    | [] => some none
    | [s] => (parseBody629 s).map some
    | _ => none
  return ⟨r,head,scopes,outs,body⟩

def parseDecl629 (s : String) : Option Decl629 := do
  let h::xs := splitAll s "\n" | none
  if h.startsWith "role " then (parseRole629 h xs).map .role
  else if h.startsWith "impl " then (parseImpl629 h xs).map .impl
  else
    let .enum n t ← I122.parseDecl s | none
    some (.enum n t)
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiCore631.lean:8-19
inductive Pat where
  | var (name : String)
  | nominal (name : String)
  | list (item : Pat)
  | record (field : String) (value : Pat)
  deriving DecidableEq, Repr

def Pat.emit : Pat → String
  | .var u => "'" ++ u
  | .nominal n => n
  | .list x => "(list " ++ x.emit ++ ")"
  | .record f x => "({" ++ f ++ ": " ++ x.emit ++ "})"
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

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

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiSource631.lean:71-88
structure Role2 where
  declaration : Role629
  arity : Nat
  deriving DecidableEq, Repr

structure Where2 where
  role : String
  args : List Pat
  named : Option (String × Rhs)
  deriving DecidableEq, Repr

structure Impl2 where
  role : String
  heads : List Pat
  wheres : List Where2
  outputs : List (String × Rhs629)
  body : Option (String × Body)
  deriving DecidableEq, Repr

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiSource631.lean:113-157
def Role2.header (r : Role2) : String :=
  "role " ++ r.declaration.name ++ (if r.arity = 2 then " 'x 'y:" else " 'x:")

def Role2.signature (r : Role2) : String :=
  "    our x." ++ r.declaration.method ++
    (if r.arity = 2 then ": 'y -> " else ": () -> ") ++ r.declaration.returns

def multiBodyLine (p : String × Body) : String :=
  "    our x." ++ p.1 ++ " y = " ++ p.2.emit

def Role2.emit (r : Role2) : String :=
  let d := r.declaration
  String.intercalate "\n" ([r.header] ++ d.types.map typeLine ++ [r.signature] ++
    d.defaultBody.toList.map (if r.arity = 2 then multiBodyLine else bodyLine))

def Where2.emit (w : Where2) : String :=
  "    where " ++ w.role ++ "(" ++
    String.intercalate ", " (w.args.map Pat.emit ++
      w.named.toList.map (fun (n,x) => n ++ " = " ++ x.emit)) ++ ")"

def Impl2.header (d : Impl2) : String :=
  "impl " ++ d.role ++ " " ++ String.intercalate " " (d.heads.map Pat.emit) ++
    (if d.wheres.isEmpty && d.outputs.isEmpty && d.body.isNone then "" else ":")

def Impl2.emit (d : Impl2) : String :=
  String.intercalate "\n" ([d.header] ++ d.wheres.map Where2.emit ++ d.outputs.map outLine ++
    d.body.toList.map multiBodyLine)

private def parseMultiBody (s : String) : Option (String × Body) := do
  let (n,b) ← splitFirst (← unframe s "    our x." "") " y = "
  return (← ident n,← parseBody b)

def parseRole2 (h : String) (body : List String) : Option Role2 := do
  let (n,arity) ← if h.endsWith " 'x 'y:" then
      some (← ident (← unframe h "role " " 'x 'y:"),2)
    else some (← ident (← unframe h "role " " 'x:"),1)
  let tys := body.takeWhile (·.startsWith "    type ")
  let sig::rest := body.drop tys.length | none
  let (m,t) ← splitFirst (← unframe sig "    our x." "")
    (if arity = 2 then ": 'y -> " else ": () -> ")
  let b ← match rest with
    | [] => some none
    | [s] => (if arity = 2 then parseMultiBody s else parseBody629 s).map some
    | _ => none
  return ⟨⟨n,← tys.mapM I122.parseRoleAssoc,← ident m,← ident t,b⟩,arity⟩
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiFirstFieldTrial631.lean:9-23
private def readFirstFieldAux : Nat → String → Option Pat
  | 0,_ => none
  | fuel+1,s => do
    if s.startsWith "(list " then
      return .list (← readFirstFieldAux fuel (← unframe s "(list " ")"))
    else if s.startsWith "({" then
      let (n,v) ← splitFirst (← unframe s "({" "})") ": "
      return .record (← ident n) (← readFirstFieldAux fuel v)
    else if s.startsWith "'" then
      return .var (← ident (← unframe s "'" ""))
    else
      return .nominal (← ident s)

def readFirstFieldTrial (s : String) : Option Pat :=
  readFirstFieldAux (s.utf8ByteSize+1) s
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631.lean:8-48
private def headTokensTrial : List Char → Nat → List Char → List String → Option (List String)
  | [], 0, word, ws => some ((String.ofList word.reverse :: ws).reverse)
  | [], _+1, _, _ => none
  | c::cs, n, word, ws =>
    if c = '(' then headTokensTrial cs (n+1) (c::word) ws
    else if c = ')' then
      if n = 0 then none else headTokensTrial cs (n-1) (c::word) ws
    else if c = ' ' && n = 0 then
      headTokensTrial cs n [] (String.ofList word.reverse::ws)
    else headTokensTrial cs n (c::word) ws

private def parseHeadsTrial (s : String) : Option (List Pat) :=
  headTokensTrial s.toList 0 [] [] >>= List.mapM readFirstFieldTrial

private def parseBodyTrial (s : String) : Option (String × Body) := do
  let (n,b) ← splitFirst (← unframe s "    our x." "") " y = "
  return (← ident n,← parseBody b)

def parseWhereTrial (s : String) : Option Where2 := do
  let (n,ps) ← splitFirst (← unframe s "    where " ")") "("
  let n ← ident n
  let pts := splitAll ps ", "
  let ordinary := pts.takeWhile (fun x => !x.contains '=')
  let ow ← match pts.drop ordinary.length with
    | [] => some none
    | [p] => do
      let (nm,rr) ← split2 p " = "
      some (some (← ident nm,← parseRhs rr))
    | _ => none
  return ⟨n,← ordinary.mapM readFirstFieldTrial,ow⟩

def parseImplTrial (h : String) (body : List String) : Option Impl2 := do
  let (n,p) ← splitFirst (← unframe h "impl " (if body.isEmpty then "" else ":")) " "
  let ls := body.takeWhile (·.startsWith "    where ")
  let after := body.drop ls.length
  let os := after.takeWhile (·.startsWith "    type ")
  let b ← match after.drop os.length with
    | [] => some none
    | [s] => (parseBodyTrial s).map some
    | _ => none
  return ⟨← ident n,← parseHeadsTrial p,← ls.mapM parseWhereTrial,← os.mapM parseOut,b⟩
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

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
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643.lean:100-104
def readCallLine (s : String) : Option (String × String × String × WrittenArg) := do
  let (n,rt) ← splitFirst (← unframe s "my " ")") " = ("
  let (a,rs) ← splitFirst rt ")."
  let (m,b) ← splitFirst rs " ("
  return (← ident n,a,← ident m,← parseArg b)
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.lean:8-113
structure OriginalFile where
  path : String
  bytes : ByteArray

/-- The file and row of the authored consumer occurrence. The row is
zero-based among the canonical blocks, counting both terminal call rows. -/
structure OriginalOccurrence where
  path : String
  row : Nat
  deriving DecidableEq, Repr

/-- A byte location is file-qualified before any repacking. -/
structure FileSite where
  path : String
  row : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Block where
  text : String
  origin : FileSite
  deriving DecidableEq, Repr

private def uniqueFile (files : List OriginalFile) (path : String) : Option OriginalFile :=
  match files.filter (fun file => file.path == path) with
  | [file] => some file
  | _ => none

private def locateBlocks (file : OriginalFile) : List String → Nat → Nat → List Block
  | [], _, _ => []
  | text :: rest, row, lo =>
      let hi := lo + text.utf8ByteSize
      ⟨text,⟨file.path,row,lo,hi⟩⟩ :: locateBlocks file rest (row+1) (hi+2)

/-- Read the original UTF-8, and attest each block against its original
byte window before any visibility prefix is stripped. -/
def readOriginalBlocks (file : OriginalFile) : Option (List Block) := do
  let text ← String.fromUTF8? file.bytes
  let body ← unframe text "" "\n"
  let parts := splitAll body "\n\n"
  if parts.any (·.isEmpty) || body != String.intercalate "\n\n" parts ||
      !(decide (text.toUTF8 = file.bytes)) then none else
    let bs := locateBlocks file parts 0 0
    if bs.all (fun b => b.origin.lo < b.origin.hi && b.origin.hi ≤ file.bytes.size &&
        decide (file.bytes.extract b.origin.lo b.origin.hi = b.text.toUTF8)) then some bs else none

/-- The direct-file scope uses a literal unqualified identifier followed
by a semicolon, not a name inferred from an existing neighboring file. -/
def readDirectMod (block : Block) : Option String := do
  let name ← ident (← unframe block.text "mod " ";")
  if block.text == "mod " ++ name ++ ";" then some name else none

/-- A small candidate for explicit local name binding. No glob, version,
alias, or re-export is implemented by this reader. -/
def readDirectUse (block : Block) : Option (String × String) := do
  let (m,n) ← split2 (← unframe block.text "use " "") "::"
  let a ← ident m
  let b ← ident n
  if block.text == "use " ++ a ++ "::" ++ b then some (a,b) else none

structure DirectChild where
  name : String
  declaredAt : FileSite
  file : OriginalFile
  blocks : List Block

/-- Only the name.yu layout is implemented. If the alternative exists,
reject the input as outside this slice, even if name.yu also exists. -/
def readChild (files : List OriginalFile) (decl : Block) : Option DirectChild := do
  let name ← readDirectMod decl
  if files.any (fun file => file.path == name ++ "/mod.yu") then none else
    let file ← uniqueFile files (name ++ ".yu")
    let blocks ← readOriginalBlocks file
    return ⟨name,decl.origin,file,blocks⟩

structure ReadEntry where
  file : OriginalFile
  directives : List Block
  children : List DirectChild
  nameUses : List (String × String)
  core : List Block

def entryShapeOK (path : String) (children : List DirectChild)
    (nameUses : List (String × String)) (core : List Block) : Bool :=
  let names := children.map DirectChild.name
  decide names.Nodup && !(children.any (fun c => c.file.path == path)) &&
    !(children.any (fun c => c.blocks.any (fun b => b.text.startsWith "mod "))) &&
    nameUses.all (fun u => names.contains u.1) && !core.isEmpty

/-- Locate only direct loads written in this actual entry. Entry-level
directives precede the old core. Nested loading is outside this slice;
uses are read as source data, not yet bound to authored declarations. -/
def readEntry (files : List OriginalFile) (path : String) : Option ReadEntry := do
  let _ ← ident (← unframe path "" ".yu")
  let file ← uniqueFile files path
  let bs ← readOriginalBlocks file
  let directives := bs.takeWhile (fun b => b.text.startsWith "mod " || b.text.startsWith "use ")
  let core := bs.drop directives.length
  let mods := directives.filter (·.text.startsWith "mod ")
  let uses := directives.filter (·.text.startsWith "use ")
  let children ← mods.mapM (readChild files)
  let nameUses ← uses.mapM readDirectUse
  if entryShapeOK path children nameUses core then
    return ⟨file,directives,children,nameUses,core⟩
  else none

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.lean:269-298
/-- Elementwise ordered relational correspondence, with no dropped or
duplicate entry independent of the source list. -/
def Corresponds (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => P x y ∧ Corresponds P xs ys
  | _,_ => False

theorem map_read_exact (f : α → Option β) (R : α → β → Prop)
    (exactRead : ∀ a b, f a = some b ↔ R a b) (as : List α) (bs : List β) :
    as.mapM f = some bs ↔ Corresponds R as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [Corresponds]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Corresponds]
      constructor
      · rintro ⟨b,_,cs,_,h⟩
        cases h
      · intro h
        exact h.elim
    | cons b bs =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Corresponds]
      constructor
      · rintro ⟨c,h,cs,j,eq⟩
        have both : c :: cs = b :: bs := Option.some.inj eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj both
        exact ⟨(exactRead _ _).mp h,(ih _).mp j⟩
      · rintro ⟨h,j⟩
        exact ⟨b,(exactRead _ _).mpr h,bs,(ih _).mpr j,rfl⟩

/-- Public comparison accessor for the frozen local lookup. -/
def capturedUnique670 (files : List OriginalFile) (path : String) : Option OriginalFile :=
  uniqueFile files path

theorem capturedUnique670_eq (files : List OriginalFile) (path : String) :
    capturedUnique670 files path =
      (match files.filter (fun f => f.path == path) with
       | [f] => some f
       | _ => none) := rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Pilot648.lean:6-147
inductive IntroVis where
  | entryLocal
  | my
  | our
  | pub
  deriving DecidableEq, Repr

structure ImplSlice where
  introVis : IntroVis
  spelling : String
  skip : Nat
  block : Block
  deriving DecidableEq, Repr

/-- A scoped lexical intro reader. Actual impl syntax is checked by the
legacy canonical decoder after scope selection, not by this reader. -/
def readImplIntro (b : Block) : Option ImplSlice :=
  if b.text.startsWith "our impl " then
    (unframe b.text "our " "").map fun s => ⟨.our,s,4,b⟩
  else if b.text.startsWith "pub impl " then
    (unframe b.text "pub " "").map fun s => ⟨.pub,s,4,b⟩
  else if b.text.startsWith "my impl " then
    (unframe b.text "my " "").map fun s => ⟨.my,s,3,b⟩
  else if b.text.startsWith "impl " then some ⟨.entryLocal,b.text,0,b⟩
  else none

/-- For this pilot, a call is in the entry module; a direct child is a
different module in the same band. There is no cross-band candidate. -/
def viewedFromEntry (impl : ImplSlice) : Bool :=
  match impl.introVis with
  | .our | .pub => true
  | _ => false

structure PackedBlock where
  original : Block
  dropBytes : Nat
  text : String
  deriving DecidableEq, Repr

def PackedBlock.literal (b : Block) : PackedBlock := ⟨b,0,b.text⟩

def ImplSlice.packed (i : ImplSlice) : PackedBlock := ⟨i.block,i.skip,i.spelling⟩

structure PackedEntry where
  blocks : List PackedBlock
  staticBlocks : List PackedBlock
  visibleImpls : List FileSite
  bindings : List (String × FileSite)
  call : FileSite

def PackedEntry.emit (p : PackedEntry) : String :=
  String.intercalate "\n\n" (p.blocks.map (·.text)) ++ "\n"

private def readExportEnum (b : Block) : Option (String × PackedBlock) := do
  let text ← unframe b.text "pub " ""
  let .enum n _ ← parseDecl629 text | none
  return (n,⟨b,4,text⟩)

private def takeExport (c : DirectChild) (b : Block) :
    Option ((String × String) × PackedBlock) :=
  (readExportEnum b).map fun (n,s) => ((c.name,n),s)

private def namesInCode (s : String) : List String :=
  let pattern := s.toList.foldl (fun (st : Bool × List Char) c =>
    if c = '"' then (!st.1,' ' :: st.2)
    else if st.1 || !(c.isAlphanum || c = '_') then (st.1,' ' :: st.2)
    else (st.1,c :: st.2)) (false,[])
  splitAll (String.ofList pattern.2.reverse) " "

private def anyImportedNameInChildImpl (xs : List String) (i : ImplSlice) : Bool :=
  (namesInCode i.spelling).any (fun n => xs.contains n)

private def declaredName (block : String) : Option String :=
  match (namesInCode block).filter (!·.isEmpty) with
  | k :: n :: _ =>
    if ["role","enum","struct","my"].contains k then some n else none
  | _ => none

structure ScopeRows where
  rootDecls : List Block
  recur : Block
  calls : Block
  producerText : String
  callText : String
  childExports : List ((String × String) × PackedBlock)
  childImpls : List ImplSlice

private def allExports (children : List DirectChild) :
    Option (List ((String × String) × PackedBlock)) :=
  (children.mapM fun (c : DirectChild) => (c.blocks.filter (·.text.startsWith "pub enum ")).mapM (takeExport c)).map List.flatten

private def implInputs (children : List DirectChild) : List Block :=
  (children.flatMap (·.blocks)).filter (fun b => !b.text.startsWith "pub enum ")

private def scopeRows (r : ReadEntry) : Option ScopeRows := do
  let calls :: recur :: revDecls := r.core.reverse | none
  let [pd,co] := splitAll calls.text "\n" | none
  let exports ← allExports r.children
  let childImpls ← (implInputs r.children).mapM readImplIntro
  return ⟨revDecls.reverse,recur,calls,pd,co,exports,childImpls⟩

def ScopeRows.importedNames (s : ScopeRows) : List String := s.childExports.map (·.1.2)

private def scopedGuards (r : ReadEntry) (q : OriginalOccurrence) (s : ScopeRows) : Bool :=
  !s.producerText.isEmpty && !s.callText.isEmpty && q.path == r.file.path &&
  q.row == s.calls.origin.row+1 &&
  decide s.importedNames.Nodup && decide r.nameUses.Nodup &&
  s.childExports.all (fun x => r.nameUses.contains x.1) &&
  r.nameUses.all (fun u => s.childExports.any (·.1 == u)) &&
  !(s.rootDecls ++ [s.recur,s.calls]).any (fun b =>
    (declaredName b.text).elim false (fun n => s.importedNames.contains n)) &&
  !(declaredName s.callText).elim false (fun n => s.importedNames.contains n) &&
  !s.childImpls.any (fun i => i.introVis == .entryLocal ||
    anyImportedNameInChildImpl s.importedNames i)

def rootSourceBlock (b : Block) : PackedBlock :=
  (readImplIntro b).elim (PackedBlock.literal b) ImplSlice.packed

def ScopedPrefix (s : ScopeRows) : List PackedBlock :=
  let rootDecls := s.rootDecls.map rootSourceBlock
  let prefixUpper := rootDecls.takeWhile (fun b => b.text.startsWith "struct ")
  prefixUpper ++ s.childExports.map (·.2) ++ rootDecls.drop prefixUpper.length

def ScopedSuffix (s : ScopeRows) : List PackedBlock :=
  [PackedBlock.literal s.recur,PackedBlock.literal s.calls]

def ScopedCall (q : OriginalOccurrence) (s : ScopeRows) : FileSite :=
  ⟨q.path,q.row,s.calls.origin.lo+s.producerText.utf8ByteSize+1,s.calls.origin.hi⟩

/-- Entry layout pilot: explicitly imported public single-tag enums may
come from loaded children. Imported names are unique and may be used in
the entry's original code; child impls still use entry-declared names
only. Upper companion syntax stays in its original prefix. -/
def packEntry (r : ReadEntry) (q : OriginalOccurrence) : Option PackedEntry := do
  let s ← scopeRows r
  if scopedGuards r q s then
    let visible := s.childImpls.filter viewedFromEntry
    return ⟨ScopedPrefix s ++ visible.map ImplSlice.packed ++ ScopedSuffix s,
      ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s,
      (s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++ visible.map (·.block.origin),
      s.childExports.map (fun (k,b) => (k.2,b.original.origin)), ScopedCall q s⟩
  else none

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Pilot648.lean:257-269
theorem correspondence_mem_right {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Corresponds R xs ys) {y : β} (m : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Corresponds] at h m
  | cons x xs ih =>
    cases ys with
    | nil => simp at m
    | cons z zs =>
      have both : R x z ∧ Corresponds R xs zs := h
      rcases List.mem_cons.mp m with rfl|tail
      · exact ⟨x,List.mem_cons_self,both.1⟩
      · obtain ⟨v,a,b⟩ := ih both.2 tail
        exact ⟨v,List.mem_cons_of_mem x a,b⟩
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:10-253
structure NameWindow where
  name : String
  site : FileSite
  deriving DecidableEq, Repr

private def atToken (b : PackedBlock) (lineStart : Nat) (pref name : String) : NameWindow :=
  let lo := b.original.origin.lo + b.dropBytes + lineStart + pref.utf8ByteSize
  ⟨name, {b.original.origin with lo := lo, hi := lo + name.utf8ByteSize}⟩

structure RoleMethods where
  role : NameWindow
  arity : Nat
  signature : NameWindow
  defaulted : Bool
  deriving DecidableEq, Repr

structure ImplMethods where
  role : NameWindow
  arity : Nat
  own : List NameWindow
  deriving DecidableEq, Repr

private def roleRecord (b : PackedBlock) (h : String) (body : List String)
    (r : Role2) : RoleMethods :=
  let d := r.declaration
  let prior := h :: body.take d.types.length
  ⟨atToken b 0 "role " d.name, r.arity,
    atToken b (I122.linesBytes prior) "    our x." d.method, d.defaultBody.isSome⟩

/-- Role syntax is inherited: one declared method, and its own default
counts only if it bears that declared name. -/
def roleMethods (b : PackedBlock) : Option RoleMethods := do
  let h :: body := splitAll b.text "\n" | none
  let r ← parseRole2 h body
  if r.emit == b.text && r.declaration.defaultBody.all (fun m => m.1 == r.declaration.method)
  then some (roleRecord b h body r) else none

def RoleRowWritten (b : PackedBlock) (r : RoleMethods) : Prop :=
  ∃ h body decl, splitAll b.text "\n" = h :: body ∧ parseRole2 h body = some decl ∧
    decl.emit = b.text ∧
    (∀ m ∈ decl.declaration.defaultBody.toList, m.1 = decl.declaration.method) ∧
    r = roleRecord b h body decl

theorem role_row_exact (b : PackedBlock) (r : RoleMethods) :
    roleMethods b = some r ↔ RoleRowWritten b r := by
  unfold roleMethods RoleRowWritten
  cases ls : splitAll b.text "\n" with
  | nil => simp
  | cons h body =>
    constructor
    · intro read
      obtain ⟨decl,hd,got⟩ := Option.bind_eq_some_iff.mp read
      split at got
      next ok =>
        have pair : decl.emit = b.text ∧
            decl.declaration.defaultBody.all (fun m => m.1 == decl.declaration.method) = true := by
          simpa only [Bool.and_eq_true, beq_iff_eq] using ok
        refine ⟨h,body,decl,rfl,hd,pair.1,?_,(Option.some.inj got).symm⟩
        cases dd : decl.declaration.defaultBody with
        | none => simp
        | some v =>
          intro m hm
          have eq : m = v := by simpa [dd] using hm
          subst m
          simpa [dd] using pair.2
      · contradiction
    · rintro ⟨h',body',decl,e,hd,emit,dd,hr⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      have all : decl.declaration.defaultBody.all (fun m => m.1 == decl.declaration.method) = true := by
        cases h : decl.declaration.defaultBody with
        | none => simp
        | some v => simpa [h] using dd v (by simp [h])
      subst r
      exact Option.bind_eq_some_iff.mpr ⟨decl,hd,by simp [emit,all]⟩

private def ownPrefix (arity : Nat) : String := if arity = 1 then " u = " else " y = "

private def readOwn (arity : Nat) (s : String) : Option String := do
  let lhs := "    our x."
  let sep := ownPrefix arity
  let (n, value) ← splitFirst (← unframe s lhs "") sep
  let name ← ident n
  let body ← parseBody value
  if s == lhs ++ name ++ sep ++ body.emit then some name else none

private def readHelper (s : String) : Option Unit := do
  let (lhs,rhs) ← splitFirst (← unframe s "    my " "") " = "
  let n ← ident lhs
  let v ← parseBody rhs
  if s == "    my " ++ n ++ " = " ++ v.emit then some () else none

private def ownWindows (b : PackedBlock) (arity : Nat) :
    List String → Nat → Option (List NameWindow)
  | [], _ => some []
  | line :: tail, offset => do
    if line.startsWith "    our " then
      let name ← readOwn arity line
      let rest ← ownWindows b arity tail (offset + line.utf8ByteSize + 1)
      return atToken b offset "    our x." name :: rest
    else do
      let _ ← readHelper line
      ownWindows b arity tail (offset + line.utf8ByteSize + 1)

private def checkDeclPrefix (arity : Nat) (scopes outs : List String) : Bool :=
  scopes.all (fun s =>
    if arity = 1 then (parseScope629 s).any (fun p => p.emit == s)
    else (parseWhereTrial s).any (fun p => p.emit == s)) &&
  outs.all (fun s => (parseOut s).any (fun p => outLine p == s))

structure ImplFrame where
  role : NameWindow
  arity : Nat
  lines : List String
  offset : Nat

private structure ImplFrameData where
  roleName : String
  arity : Nat
  lines : List String
  offset : Nat

private def readImplFrameData (b : PackedBlock) : Option ImplFrameData := do
  let h :: body := splitAll b.text "\n" | none
  let stem ← unframe h "" (if body.isEmpty then "" else ":")
  let (role, head) ← splitFirst (← unframe stem "impl " "") " "
  let name ← ident role
  if h != "impl " ++ name ++ " " ++ head ++ (if body.isEmpty then "" else ":") then
    none
  else
    let d ← parseImplTrial stem []
    let arity := d.heads.length
    let scopes := body.takeWhile (·.startsWith "    where ")
    let types := (body.drop scopes.length).takeWhile (·.startsWith "    type ")
    if (arity != 1 && arity != 2) || d.emit != stem ||
        !checkDeclPrefix arity scopes types then none else
      return ⟨name,arity,body.drop (scopes.length + types.length),
        I122.linesBytes (h :: scopes ++ types)⟩

private def readImplFrame (b : PackedBlock) : Option ImplFrame :=
  (readImplFrameData b).map fun d =>
    ⟨atToken b 0 "impl " d.roleName,d.arity,d.lines,d.offset⟩

private theorem impl_frame_path (b : PackedBlock) (t : ImplFrame)
    (h : readImplFrame b = some t) : t.role.site.path = b.original.origin.path := by
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- Lexically recover the role use and **all** written implementing method
names, without using the single-body implementation decoder on those bodies. -/
def implMethods (b : PackedBlock) : Option ImplMethods := do
  let t ← readImplFrame b
  let own ← ownWindows b t.arity t.lines t.offset
  return ⟨t.role,t.arity,own⟩

/-- Lexical, ordered membership conditions on original body lines. The helper
and implementing-method cases differ even if their names have the same text. -/
private def OwnLinesWritten (b : PackedBlock) (arity : Nat) :
    List String → Nat → List NameWindow → Prop
  | [], _, own => own = []
  | line :: tail, offset, own =>
    if line.startsWith "    our " then
      ∃ name rest, readOwn arity line = some name ∧
        OwnLinesWritten b arity tail (offset + line.utf8ByteSize + 1) rest ∧
        own = atToken b offset "    our x." name :: rest
    else readHelper line = some () ∧ OwnLinesWritten b arity tail (offset + line.utf8ByteSize + 1) own

private theorem own_lines_exact (b : PackedBlock) (arity : Nat) (lines : List String)
    (offset : Nat) (own : List NameWindow) :
    ownWindows b arity lines offset = some own ↔ OwnLinesWritten b arity lines offset own := by
  induction lines generalizing offset own with
  | nil => simp [ownWindows, OwnLinesWritten, eq_comm]
  | cons line rest ih =>
    by_cases h : line.startsWith "    our "
    · simp only [ownWindows, OwnLinesWritten, h, ite_true]
      change ((readOwn arity line).bind (fun name =>
        (ownWindows b arity rest (offset + line.utf8ByteSize + 1)).bind
          (fun tail => some (atToken b offset "    our x." name :: tail)))) = some own ↔ _
      simp only [Option.bind_eq_some_iff, Option.some.injEq, ih]
      constructor
      · rintro ⟨name,rn,tail,rt,e⟩
        exact ⟨name,tail,rn,rt,e.symm⟩
      · rintro ⟨name,tail,rn,rt,e⟩
        exact ⟨name,rn,tail,rt,e.symm⟩
    · simp only [ownWindows, OwnLinesWritten, h]
      change (readHelper line).bind (fun _ =>
          ownWindows b arity rest (offset + line.utf8ByteSize + 1)) = some own ↔ _
      rw [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨u,read,written⟩
        cases u
        exact ⟨read,(ih _ _).mp written⟩
      · rintro ⟨read,written⟩
        exact ⟨(),read,(ih _ _).mpr written⟩

def ImplRowWritten (b : PackedBlock) (i : ImplMethods) : Prop :=
  ∃ t, readImplFrame b = some t ∧ i.role = t.role ∧ i.arity = t.arity ∧
    OwnLinesWritten b t.arity t.lines t.offset i.own

theorem impl_row_exact (b : PackedBlock) (i : ImplMethods) :
    implMethods b = some i ↔ ImplRowWritten b i := by
  unfold implMethods ImplRowWritten
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, own_lines_exact]
  constructor
  · rintro ⟨t,ht,own,ho,e⟩
    cases Option.some.inj e
    exact ⟨t,ht,rfl,rfl,ho⟩
  · rintro ⟨t,ht,hr,ha,ho⟩
    refine ⟨t,ht,i.own,ho,?_⟩
    cases i
    simp_all

structure LoadedMethods where
  roles : List RoleMethods
  impls : List ImplMethods
  deriving DecidableEq, Repr

def readLoadedMethods (p : PackedEntry) : Option LoadedMethods := do
  let rs ← (p.staticBlocks.filter (·.text.startsWith "role ")).mapM roleMethods
  let impls ← (p.staticBlocks.filter (·.text.startsWith "impl ")).mapM implMethods
  return ⟨rs,impls⟩

/-- The lexical views share only the documented token/line readers; neither
the old operational scope gate nor any resolution or wire is read here. -/
def LoadedMethodsWritten (p : PackedEntry) (s : LoadedMethods) : Prop :=
  Corresponds RoleRowWritten
    (p.staticBlocks.filter (·.text.startsWith "role ")) s.roles ∧
  Corresponds ImplRowWritten
    (p.staticBlocks.filter (·.text.startsWith "impl ")) s.impls

theorem read_loaded_methods_exact (p : PackedEntry) (s : LoadedMethods) :
    readLoadedMethods p = some s ↔ LoadedMethodsWritten p s := by
  rcases s with ⟨roles, impls⟩
  have roleEq := map_read_exact roleMethods RoleRowWritten
    role_row_exact (p.staticBlocks.filter (·.text.startsWith "role ")) roles
  have implEq := map_read_exact implMethods ImplRowWritten
    impl_row_exact (p.staticBlocks.filter (·.text.startsWith "impl ")) impls
  constructor
  · intro h
    obtain ⟨rs,hr,ims,hi,h⟩ := by
      simpa only [readLoadedMethods, Option.bind_eq_bind, Option.bind_eq_some_iff] using h
    cases Option.some.inj h
    exact ⟨roleEq.mp hr,implEq.mp hi⟩
  · rintro ⟨hr,hi⟩
    simp [readLoadedMethods, roleEq.mpr hr, implEq.mpr hi]

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:255-275
inductive MethodFaultKind where
  | missing
  | unexpected
  deriving DecidableEq, Repr

structure MethodFault where
  kind : MethodFaultKind
  role : NameWindow
  implementation : NameWindow
  signature : NameWindow
  method : NameWindow
  deriving DecidableEq, Repr

def missingMethod (i : ImplMethods) (r : RoleMethods) : MethodFault :=
  ⟨.missing,r.role,i.role,r.signature,r.signature⟩

def unexpectedMethod (i : ImplMethods) (r : RoleMethods) (m : NameWindow) : MethodFault :=
  ⟨.unexpected,r.role,i.role,r.signature,m⟩

private def sameRole (i : ImplMethods) (r : RoleMethods) : Bool :=
  r.role.name == i.role.name

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:292-300
private def faultsAt (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  (if r.defaulted || i.own.any (fun m => m.name == r.signature.name) then []
   else [missingMethod i r]) ++
  (i.own.filter (fun m => m.name != r.signature.name)).map (unexpectedMethod i r)

private def bindRole (s : LoadedMethods) (i : ImplMethods) : Option RoleMethods :=
  match s.roles.filter (sameRole i) with
  | [r] => if i.arity == r.arity then some r else none
  | _ => none

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:316-318
def methodFaults (s : LoadedMethods) : Option (List MethodFault) := do
  let groups ← s.impls.mapM fun i => (bindRole s i).map (faultsAt i)
  return groups.flatten

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:423-427
def checksName (files : List OriginalFile) (n : NameWindow) : Bool :=
  match files.filter (fun f => f.path == n.site.path) with
  | [f] => decide (n.site.lo < n.site.hi ∧ n.site.hi ≤ f.bytes.size ∧
      f.bytes.extract n.site.lo n.site.hi = n.name.toUTF8)
  | _ => false

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:440-441
def checkedFault (files : List OriginalFile) (d : MethodFault) : Bool :=
  [d.role,d.implementation,d.signature,d.method].all (checksName files)

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:447-448
def lexicalPack (files : List OriginalFile) (q : OriginalOccurrence) : Option PackedEntry :=
  readEntry files q.path >>= fun e => packEntry e q

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:459-498
def LoadedMethods.tokens (s : LoadedMethods) : List NameWindow :=
  (s.roles.flatMap fun r => [r.role,r.signature]) ++
  (s.impls.flatMap fun i => i.role :: i.own)

private theorem own_lines_paths (b : PackedBlock) (arity : Nat) (ls : List String)
    (pos : Nat) (ns : List NameWindow) (h : OwnLinesWritten b arity ls pos ns) :
    ∀ n ∈ ns, n.site.path = b.original.origin.path := by
  induction ls generalizing pos ns with
  | nil =>
    change ns = [] at h
    subst ns
    simp
  | cons l ls ih =>
    unfold OwnLinesWritten at h
    split at h
    · obtain ⟨name,tail,_,written,rfl⟩ := h
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · rfl
      · exact ih _ _ written n hn
    · exact ih _ _ h.2

/-- Every token in the separate method roster refers to an actual packed
static block, including tokens of entry-hidden child definitions. -/
theorem loaded_token_origin650 (p : PackedEntry) (s : LoadedMethods)
    (written : LoadedMethodsWritten p s) (n : NameWindow) (hn : n ∈ s.tokens) :
    ∃ b ∈ p.staticBlocks, n.site.path = b.original.origin.path := by
  rcases List.mem_append.mp hn with hr | hi
  · obtain ⟨r,mr,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,mb,⟨h,body,decl,_,_,_,_,rfl⟩⟩ := correspondence_mem_right written.1 mr
    refine ⟨b,(List.mem_filter.mp mb).1,?_⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> rfl
  · obtain ⟨i,mi,hm⟩ := List.mem_flatMap.mp hi
    obtain ⟨b,mb,t,ht,role,_,own⟩ := correspondence_mem_right written.2 mi
    refine ⟨b,(List.mem_filter.mp mb).1,?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [role]
      exact impl_frame_path b t ht
    · exact own_lines_paths b t.arity _ _ _ own n hm

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Static650.lean:530-533
def readMethodFaults (files : List OriginalFile) (q : OriginalOccurrence) : Option (List MethodFault) := do
  let p ← lexicalPack files q
  let s ← readLoadedMethods p
  if s.tokens.all (checksName files) then methodFaults s else none
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
/-- Inactive stand-in for the C648 normal route. Nothing about normal answers is checked. -/
abbrev Pilot648 := Unit
def runPilot648 (_ : List OriginalFile) (_ : OriginalOccurrence) : Option Pilot648 := none
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Goal650.lean:6-18
inductive Pilot650 where
  | staticRejected (faults : List MethodFault)
  | resolved (answer : Pilot648)
  deriving DecidableEq, Repr

def runPilot650 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let faults ← readMethodFaults files q
  match faults with
  | [] => (runPilot648 files q).map Pilot650.resolved
  | d :: ds => some (.staticRejected (d :: ds))

def checkPilot650 (files : List OriginalFile) (q : OriginalOccurrence) (o : Pilot650) : Bool :=
  decide (runPilot650 files q = some o)
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open I125Upper643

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
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open I125Upper643

-- lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.lean:6-18
def occurrenceGuard (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any (fun p => readOccurrence files p.call)

/-- The old checked answer is unchanged. The old diagnostic is returned
only when the original terminal occurrence also has written call syntax. -/
def runPilot651 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let out ← runPilot650 files q
  match out with
  | .resolved _ => some out
  | .staticRejected _ => if occurrenceGuard files q then some out else none

def checkPilot651 (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650) : Bool :=
  decide (runPilot651 files q = some out)
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

