import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Goal626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

/-- One visibly written recursion. Keep the RHS names so a different
callee or binder is not silently turned into direct recursion. -/
structure Rec where
  name : String
  param : String
  annotation : String
  field : String
  callee : String
  argument : String
  deriving DecidableEq, Repr

structure DemandCall where
  binding : String
  callee : String
  argument : String
  method : String
  deriving DecidableEq, Repr

structure Document where
  decls : File
  recursion : Rec
  producer : Call
  consumer : DemandCall
  deriving DecidableEq, Repr

def Rec.prefix (a : Rec) : String :=
  "my " ++ a.name ++ "(" ++ a.param ++ ": " ++ a.annotation ++ ") = {"

def Rec.emit (a : Rec) : String :=
  a.prefix ++ a.field ++ ": " ++ a.callee ++ " " ++ a.argument ++ "}"

def DemandCall.prefix (a : DemandCall) : String :=
  "my " ++ a.binding ++ " = [" ++ a.callee ++ " "

def DemandCall.emit (a : DemandCall) : String :=
  a.prefix ++ a.argument ++ "]." ++ a.method ++ " ()"

def Document.size (f : Document) : Nat := f.decls.length + 3
def Document.recRow (f : Document) : Nat := f.decls.length
def Document.producerRow (f : Document) : Nat := f.recRow + 1
def Document.consumerRow (f : Document) : Nat := f.producerRow + 1

/-- A view, not alternate source input: the last slot makes all
declaration byte offsets agree with their actual blank separators. -/
def Document.registry (f : Document) : File := f.decls ++ [.call f.producer]

def Document.declBytes (f : Document) : Nat :=
  (f.decls.map (fun r => r.emit.utf8ByteSize + 2)).sum

def Document.fieldSite (f : Document) : Site :=
  let lo := f.declBytes + f.recursion.prefix.utf8ByteSize
  ⟨lo,lo+f.recursion.field.utf8ByteSize⟩

def Document.recCallSite (f : Document) : Site :=
  let lo := f.declBytes + f.recursion.prefix.utf8ByteSize + (f.recursion.field ++ ": ").utf8ByteSize
  ⟨lo,lo+(f.recursion.callee ++ " " ++ f.recursion.argument).utf8ByteSize⟩

def Document.useSite (f : Document) : Site :=
  let lo := f.declBytes + f.recursion.emit.utf8ByteSize + 2 +
    f.producer.emit.utf8ByteSize + 1 + f.consumer.prefix.utf8ByteSize
  ⟨lo,lo+f.consumer.argument.utf8ByteSize⟩

def Document.emit (f : Document) : String :=
  String.intercalate "\n\n" (f.decls.map Row.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]) ++ "\n"

def Rec.lexical (a : Rec) : Bool :=
  names [a.name,a.param,a.annotation,a.field,a.callee,a.argument]

def DemandCall.lexical (a : DemandCall) : Bool :=
  names [a.binding,a.callee,a.argument,a.method]

def parseRec (s : String) : Option Rec := do
  let (l,r) ← split2 (← unframe s "my " "}") ") = {"
  let (n,x) ← split2 l "("
  let (p,t) ← split2 x ": "
  let (fld,app) ← split2 r ": "
  let (b,v) ← split2 app " "
  return ⟨← ident n, ← ident p, ← ident t, ← ident fld, ← ident b, ← ident v⟩

def parseDemandCall (s : String) : Option DemandCall := do
  let (b,r) ← split2 (← unframe s "my " " ()") " = ["
  let (app,m) ← split2 r "]."
  let (fn,arg) ← split2 app " "
  return ⟨← ident b, ← ident fn, ← ident arg, ← ident m⟩

def parseDecl (s : String) : Option Row := do
  let [d] ← parseBlock s | none
  if sourceDecl d then some d else none

def decodeDocument (bytes : ByteArray) : Option Document := do
  let s ← String.fromUTF8? bytes
  let body ← unframe s "" "\n"
  let (calls :: recursive :: backwards) := (splitAll body "\n\n").reverse | none
  let decls ← backwards.reverse.mapM parseDecl
  let [a,b] := splitAll calls "\n" | none
  let recRow ← parseRec recursive
  let .call producer ← parseCall a | none
  let consumer ← parseDemandCall b
  let f : Document := ⟨decls,recRow,producer,consumer⟩
  if f.emit == s then some f else none

/-- Independent lexical boundary. Neither a decoder result nor a
successful typing phase is a premise. -/
def Canonical (bytes : ByteArray) (q : Nat) (f : Document) : Prop :=
  bytes = f.emit.toUTF8 ∧ q = f.consumerRow ∧
    f.decls.all sourceDecl = true ∧ f.decls.all Row.lexical = true ∧
    f.recursion.lexical = true ∧ (Row.call f.producer).lexical = true ∧
    f.consumer.lexical = true

/-- The actual downstream argument is the released value, not an
unrelated literal that happens to be written after the producer. -/
def WrittenRecUse (f : Document) : Prop :=
  f.recursion.callee = f.recursion.name ∧ f.recursion.argument = f.recursion.param ∧
  f.recursion.name ≠ f.recursion.param ∧ f.consumer.callee = f.recursion.name ∧
  f.consumer.argument = f.producer.binding ∧
  f.producer.binding ≠ f.recursion.name ∧ f.consumer.binding ≠ f.recursion.name ∧
  f.consumer.binding ≠ f.producer.binding

def checkRecUse (f : Document) : Bool :=
  @decide (WrittenRecUse f) (by unfold WrittenRecUse; infer_instance)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
