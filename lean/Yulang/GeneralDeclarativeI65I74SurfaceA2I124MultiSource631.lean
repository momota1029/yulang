import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiCore631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- Actual argument expressions in the first two ordinary positions. The
recursive expression must cite the real callee and released binding. -/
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

private def patFromChars (s : String) (fuel : Nat) : Option Pat :=
  match fuel with
  | 0 => none
  | fuel+1 => do
    if s.startsWith "(list " then
      return .list (← patFromChars (← unframe s "(list " ")") fuel)
    else if s.startsWith "({" then
      let (n,v) ← split2 (← unframe s "({" "})") ": "
      return .record (← ident n) (← patFromChars v fuel)
    else if s.startsWith "'" then
      return .var (← ident (← unframe s "'" ""))
    else
      return .nominal (← ident s)

def parsePat (s : String) : Option Pat := patFromChars s (s.utf8ByteSize + 1)

/-- Split words outside the head's parentheses. Braces and token payloads
stay inside a single parenthesized constructor term. -/
private def splitHeadChars : List Char → Nat → List Char → List String → Option (List String)
  | [], 0, word, ws => some ((String.ofList word.reverse :: ws).reverse)
  | [], _+1, _, _ => none
  | c::cs, n, word, ws =>
    if c = '(' then splitHeadChars cs (n+1) (c::word) ws
    else if c = ')' then
      if n = 0 then none else splitHeadChars cs (n-1) (c::word) ws
    else if c = ' ' && n = 0 then
      splitHeadChars cs n [] (String.ofList word.reverse::ws)
    else splitHeadChars cs n (c::word) ws

def parseHeads (s : String) : Option (List Pat) :=
  splitHeadChars s.toList 0 [] [] >>= (List.mapM parsePat)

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

structure Call2 where
  name : String
  first : WrittenArg
  method : String
  second : WrittenArg
  deriving DecidableEq, Repr

def Call2.emit (c : Call2) : String :=
  "my " ++ c.name ++ " = (" ++ c.first.emit ++ ")." ++ c.method ++ " (" ++ c.second.emit ++ ")"

def Call2.prefix (c : Call2) (i : Nat) : String :=
  let p := "my " ++ c.name ++ " = ("
  if i = 0 then p else p ++ c.first.emit ++ ")." ++ c.method ++ " ("

def Call2.argument (c : Call2) (i : Nat) : WrittenArg :=
  if i = 0 then c.first else c.second

def parseCall2 (s : String) : Option Call2 := do
  let (n,rt) ← splitFirst (← unframe s "my " ")") " = ("
  let (a,rs) ← splitFirst rt ")."
  let (m,b) ← splitFirst rs " ("
  return ⟨← ident n,← parseArg a,← ident m,← parseArg b⟩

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

def parseWhere2 (s : String) : Option Where2 := do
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
  return ⟨n,← ordinary.mapM parsePat,ow⟩

def parseImpl2 (h : String) (body : List String) : Option Impl2 := do
  let (n,p) ← splitFirst (← unframe h "impl " (if body.isEmpty then "" else ":")) " "
  let ls := body.takeWhile (·.startsWith "    where ")
  let after := body.drop ls.length
  let os := after.takeWhile (·.startsWith "    type ")
  let b ← match after.drop os.length with
    | [] => some none
    | [s] => (parseMultiBody s).map some
    | _ => none
  return ⟨← ident n,← parseHeads p,← ls.mapM parseWhere2,← os.mapM parseOut,b⟩

inductive Row2 where
  | legacy (d : Decl629)
  | role (r : Role2)
  | impl (d : Impl2)
  deriving DecidableEq, Repr

def Row2.emit : Row2 → String
  | .legacy d => d.emit
  | .role r => r.emit
  | .impl d => d.emit

def declaresMulti (block : String) : Bool :=
  block.startsWith "role " && ((splitAll block "\n").headD "").endsWith " 'x 'y:"

def implOfRole (text : String) (known : List String) : Bool :=
  let h := (splitAll text "\n").headD ""
  match splitFirst h " " with
  | some ("impl",rest) => match splitFirst rest " " with
    | some (name,_) => known.contains name
    | none => false
  | _ => false

def parseRow2 (known : List String) (text : String) : Option Row2 := do
  let h::ls := splitAll text "\n" | none
  if declaresMulti text then (parseRole2 h ls).map .role
  else if implOfRole text known then (parseImpl2 h ls).map .impl
  else (parseDecl629 text).map .legacy

structure Source2 where
  rows : List Row2
  recursion : I121.Rec
  producer : Call
  consumer : Call2
  deriving DecidableEq, Repr

def Source2.recRow (f : Source2) : Nat := f.rows.length
def Source2.producerRow (f : Source2) : Nat := f.recRow + 1
def Source2.consumerRow (f : Source2) : Nat := f.recRow + 2
def Source2.size (f : Source2) : Nat := f.recRow + 3
def Source2.rowAt (f : Source2) (i : Nat) : Nat :=
  ((f.rows.take i).map (fun r => r.emit.utf8ByteSize+2)).sum

def Source2.emit (f : Source2) : String :=
  String.intercalate "\n\n" (f.rows.map Row2.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]) ++ "\n"

def decode2 (bytes : ByteArray) : Option Source2 := do
  let text ← String.fromUTF8? bytes
  let blocks := splitAll (← unframe text "" "\n") "\n\n"
  let calls::recur::reverseDecls := blocks.reverse | none
  let [pd,co] := splitAll calls "\n" | none
  let .call producer ← parseCall pd | none
  let rows := reverseDecls.reverse
  let multiNames ← (rows.filter declaresMulti).mapM fun block => do
    let h::tail := splitAll block "\n" | none
    let r ← parseRole2 h tail
    return r.declaration.name
  let file : Source2 := ⟨← rows.mapM (parseRow2 multiNames),← I121.parseRec recur,
    producer,← parseCall2 co⟩
  if file.emit == text then some file else none

def Source2.argSite (f : Source2) (i : Nat) : Site :=
  let start := f.rowAt f.recRow + f.recursion.emit.utf8ByteSize + 2 + f.producer.emit.utf8ByteSize + 1
  partSite start [] (f.consumer.prefix i) (f.consumer.argument i).emit

def Source2.fieldSite (f : Source2) : Site :=
  partSite (f.rowAt f.recRow) [] f.recursion.prefix f.recursion.field

def Source2.recCallSite (f : Source2) : Site :=
  partSite (f.rowAt f.recRow) [] (f.recursion.prefix ++ f.recursion.field ++ ": ")
    (f.recursion.callee ++ " " ++ f.recursion.argument)

def headSites (f : Source2) (i : Nat) (d : Impl2) : List HeadSite :=
  d.heads.zipIdx |>.map fun (h,k) =>
    let precedes := (d.heads.take k).map (fun p => p.emit.utf8ByteSize+1)
    ⟨k,h,I122.slice (f.rowAt i + ("impl " ++ d.role ++ " ").utf8ByteSize + precedes.sum) h.emit⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
