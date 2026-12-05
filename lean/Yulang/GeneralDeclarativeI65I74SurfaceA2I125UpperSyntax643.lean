import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiTokens631
import Yulang.GeneralDeclarativeI65I74SurfaceS2Source576

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

/-- The upper branch is deliberately limited to one literal function field
with no spread. The receiver's field is an actual expression, not a
caller-supplied typed lookup. -/
structure FieldLit where
  field : String
  binder : String
  body : String
  deriving DecidableEq, Repr

/-- One monomorphic struct with one enum-valued field and one public
constant-body method. No module merging or imported companions. -/
structure CompanionLit where
  owner : String
  label : String
  inputEnum : String
  receiverBinder : String
  method : String
  argumentBinder : String
  body : String
  deriving DecidableEq, Repr

structure NomLit where
  owner : String
  label : String
  inputEnum : String
  tag : String
  deriving DecidableEq, Repr

def literalOK (s : String) : Prop :=
  '"' ∉ s.toList ∧ '\\' ∉ s.toList ∧ '\n' ∉ s.toList

def bodyFirstDelimiterOK (s : String) : Prop := ')' ∉ s.toList

def FieldLit.emit (t : FieldLit) : String :=
  "{" ++ t.field ++ ": \\" ++ t.binder ++ " -> " ++ (Body.string t.body).emit ++ "}"

def CompanionLit.header (d : CompanionLit) : String :=
  "struct " ++ d.owner ++ " { " ++ d.label ++ ": " ++ d.inputEnum ++ " } with:"

def CompanionLit.methodPrefix (d : CompanionLit) : String := "    our " ++ d.receiverBinder ++ "."
def CompanionLit.memberSuffix (d : CompanionLit) : String :=
  " " ++ d.argumentBinder ++ " = " ++ (Body.string d.body).emit

def CompanionLit.emit (d : CompanionLit) : String :=
  d.header ++ "\n" ++ d.methodPrefix ++ d.method ++ d.memberSuffix

def NomLit.emit (v : NomLit) : String :=
  v.owner ++ " { " ++ v.label ++ ": " ++ v.inputEnum ++ "::" ++ v.tag ++ " }"

def readString (s : String) : Option String := do
  let .string lit ← parseBody s | none
  return lit

def readField (s : String) : Option FieldLit := do
  let (l,r) ← splitFirst (← unframe s "{" "}") ": \\"
  let (arg,bs) ← splitFirst r " -> "
  return ⟨← ident l, ← ident arg, ← readString bs⟩

def readCompanionHeader (h : String) : Option (String × String × String) := do
  let (n,rest) ← splitFirst (← unframe h "struct " " } with:") " { "
  let (l,t) ← splitFirst rest ": "
  return (← ident n, ← ident l, ← ident t)

def readCompanionMethod (m : String) : Option (String × String × String × String) := do
  let (r,rest) ← splitFirst (← unframe m "    our " "") "."
  let (nm,rest) ← splitFirst rest " "
  let (arg,bs) ← splitFirst rest " = "
  return (← ident r, ← ident nm, ← ident arg, ← readString bs)

def readCompanion (s : String) : Option CompanionLit := do
  let (h,m) ← splitFirst s "\n"
  let (n,l,t) ← readCompanionHeader h
  let (r,nm,arg,bs) ← readCompanionMethod m
  return ⟨n,l,t,r,nm,arg,bs⟩

def readNom (s : String) : Option NomLit := do
  let (n,rest) ← splitFirst (← unframe s "" " }") " { "
  let (l,val) ← splitFirst rest ": "
  let (a,t) ← splitFirst val "::"
  return ⟨← ident n, ← ident l, ← ident a, ← ident t⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
