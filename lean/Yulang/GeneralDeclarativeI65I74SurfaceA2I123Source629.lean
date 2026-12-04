import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Replay627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Tokens628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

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

structure Source where
  decls : List Decl629
  recursion : I121.Rec
  producer : Call
  consumer : I121.DemandCall
  deriving DecidableEq, Repr

def Source.recRow (f : Source) : Nat := f.decls.length
def Source.producerRow (f : Source) : Nat := f.recRow + 1
def Source.consumerRow (f : Source) : Nat := f.recRow + 2
def Source.size (f : Source) : Nat := f.recRow + 3

def Source.emit (f : Source) : String :=
  String.intercalate "\n\n" (f.decls.map Decl629.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]) ++ "\n"

def rowAt (f : Source) (i : Nat) : Nat :=
  ((f.decls.take i).map (fun x => x.emit.utf8ByteSize + 2)).sum

def partSite (p : Nat) (ls : List String) (pref token : String) : Site :=
  I122.slice (p + I122.linesBytes ls + pref.utf8ByteSize) token

def scopeSite (f : Source) (i : Nat) (d : Impl629) (k : Nat) (w : Scope) : Site :=
  partSite (rowAt f i) ([d.header] ++ (d.scopes.take k).map Scope.emit) "" w.emit

def rhsSite (f : Source) (i : Nat) (d : Impl629) (k : Nat) (n : String) (rhs : Rhs629) : Site :=
  partSite (rowAt f i) ([d.header] ++ d.scopes.map Scope.emit ++ (d.outputs.take k).map outLine)
    (I122.assocPrefix n) rhs.emit

def fieldSite (f : Source) : Site :=
  partSite (rowAt f f.recRow) [] f.recursion.prefix f.recursion.field
def recCallSite (f : Source) : Site :=
  partSite (rowAt f f.recRow) [] (f.recursion.prefix ++ f.recursion.field ++ ": ")
    (f.recursion.callee ++ " " ++ f.recursion.argument)
def useSite (f : Source) : Site :=
  partSite (rowAt f f.recRow + f.recursion.emit.utf8ByteSize + 2 +
    f.producer.emit.utf8ByteSize + 1) [] f.consumer.prefix f.consumer.argument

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

def decode (bytes : ByteArray) : Option Source := do
  let text ← String.fromUTF8? bytes
  let body ← unframe text "" "\n"
  let calls::r::rev := (splitAll body "\n\n").reverse | none
  let ds ← rev.reverse.mapM parseDecl629
  let [p,q] := splitAll calls "\n" | none
  let rr ← I121.parseRec r
  let .call cp ← parseCall p | none
  let cq ← I121.parseDemandCall q
  let f : Source := ⟨ds,rr,cp,cq⟩
  if text == f.emit then some f else none

def rhsLex : Rhs → Bool
  | .named n | .outVar n => identifier n
def bodyLex : Body → Bool
  | .ctor n t => names [n,t]
  | .string s => I122.MethodBody.lexical (.literal s)
def bodyFieldLex (p : String × Body) : Bool := identifier p.1 && bodyLex p.2
def scopeLex (w : Scope) : Bool :=
  names [w.binder,w.role] && w.named.elim true (fun (n,r) => identifier n && rhsLex r)
def outLex (p : String × Rhs629) : Bool := identifier p.1 && match p.2 with
  | .ordinary r => rhsLex r
  | .project b m => names [b,m]
def declLex : Decl629 → Bool
  | .enum n t => names [n,t]
  | .role r => names [r.name,r.method,r.returns] &&
      r.types.all (fun p => identifier p.1 && p.2.elim true identifier) &&
      r.defaultBody.elim true bodyFieldLex
  | .impl d => names [d.role,match d.head with | .named n | .listVar n => n] &&
      d.scopes.all scopeLex && d.outputs.all outLex && d.body.elim true bodyFieldLex

def Canonical (bytes : ByteArray) (q : Nat) (f : Source) : Prop :=
  bytes = f.emit.toUTF8 ∧ q = f.consumerRow ∧ f.decls.all declLex = true ∧
  f.recursion.lexical = true ∧ (Row.call f.producer).lexical = true ∧ f.consumer.lexical = true

/-- Only used to call the existing recursion solver. The release and
all source positions are computed using the real source, not this view. -/
def recView (f : Source) : I121.Document :=
  ⟨f.decls.map fun _ => .enum "" "",f.recursion,f.producer,f.consumer⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
