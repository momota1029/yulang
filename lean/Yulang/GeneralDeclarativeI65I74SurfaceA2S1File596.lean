import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Decode595

/-! A source-only decoder for the canonical associated-output fragment.
The state is the unconsumed character stream; byte owner ranges are
calculated only after decoding an actual declaration. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Head Operand Span Located word spelling operandText quoted)

abbrev Input := List Char
abbrev Scan (α : Type) := Input → Option (α × Input)

def run {α : Type} (p : Scan α) (s : Input) : Option (α × Input) := p s

def stripPrefix : Input → Input → Option Input
  | [], s => some s
  | a :: as, b :: bs => if a = b then stripPrefix as bs else none
  | _ :: _, [] => none

@[simp] theorem prefix_append (literal rest : Input) :
    stripPrefix literal (literal ++ rest) = some rest := by
  induction literal with
  | nil => rfl
  | cons a as ih => simp [stripPrefix, ih]

def eat (literal : String) (s : Input) : Option Input := stripPrefix literal.toList s

def inWord (c : Char) : Bool := c.isAlphanum || c == '_'

def scanWord (s : Input) : Option (String × Input) :=
  let n := String.ofList (s.takeWhile inWord)
  if word n then some (n, s.dropWhile inWord) else none

def scanNatural (s : Input) : Option (Nat × Input) := do
  let n ← (String.ofList (s.takeWhile Char.isDigit)).toNat?
  return (n, s.dropWhile Char.isDigit)

def inBody (c : Char) : Bool := c != '"' && c != '\\' && c != '\n' && c != '\r'

def scanQuoted (s : Input) : Option (String × Input) := do
  let s ← eat "\"" s
  let t ← eat "\"" (s.dropWhile inBody)
  return (String.ofList (s.takeWhile inBody), t)

def scanType (s : Input) : Option (TypePiece × Input) := do
  match s with
  | '\'' :: t =>
    let (v,t) ← scanWord t
    return (.outVar v,t)
  | _ =>
    let (v,t) ← scanWord s
    return (.named v,t)

def scanHead (s : Input) : Option (Head × Input) := do
  if s.head? == some '(' then
    let s ← eat "(list '" s
    let (b,s) ← scanWord s
    let s ← eat ")" s
    return (.list b,s)
  else
    let (n,s) ← scanWord s
    return (.named n,s)

def scanOutName (s : Input) : Option (Option String × Input) := do
  if s.head? == some 't' then
    let s ← eat "type " s
    let (n,s) ← scanWord s
    let s ← eat "\n    " s
    return (some n,s)
  else
    return (none,s)

def scanWhere (s : Input) : Option (Option Where × Input) := do
  if s.head? == some 'w' then
    let s ← eat "where '" s
    let (v,s) ← scanWord s
    let s ← eat ": " s
    let (r,s) ← scanWord s
    let s ← eat "(" s
    let (o,s) ← scanWord s
    let s ← eat " = " s
    let (rhs,s) ← scanType s
    let s ← eat ")\n    " s
    return (some ⟨v,r,o,rhs⟩,s)
  else
    return (none,s)

def scanOut (s : Input) : Option (Option Output × Input) := do
  if s.head? == some 't' then
    let s ← eat "type " s
    let (n,s) ← scanWord s
    let s ← eat " = " s
    let (t,s) ← scanType s
    let s ← eat "\n    " s
    return (some ⟨n,t⟩,s)
  else
    return (none,s)

def scanEnum (s : Input) : Option (Stmt × Input) := do
  let s ← eat "enum " s
  let (n,s) ← scanWord s
  let s ← eat " = " s
  let (tag,s) ← scanWord s
  let s ← eat "\n" s
  return (.enum n tag,s)

def scanRole (s : Input) : Option (Stmt × Input) := do
  let s ← eat "role " s
  let (n,s) ← scanWord s
  let s ← eat " '" s
  let (b,s) ← scanWord s
  let s ← eat ":\n    " s
  let (o,s) ← scanOutName s
  let s ← eat "our " s
  let (r,s) ← scanWord s
  let s ← eat "." s
  let (m,s) ← scanWord s
  let s ← eat ": () -> str\n" s
  return (.role ⟨n,b,r,m,o⟩,s)

def scanImpl (s : Input) : Option (Stmt × Input) := do
  let s ← eat "impl " s
  let (n,s) ← scanWord s
  let s ← eat " " s
  let (hd,s) ← scanHead s
  let s ← eat ":\n    " s
  let (w,s) ← scanWhere s
  let (o,s) ← scanOut s
  let s ← eat "our " s
  let (r,s) ← scanWord s
  let s ← eat "." s
  let (m,s) ← scanWord s
  let s ← eat " " s
  let (a,s) ← scanWord s
  let s ← eat " = " s
  let (body,s) ← scanQuoted s
  let s ← eat "\n" s
  return (.impl ⟨n,hd,w,o,r,m,a,body⟩,s)

def scanOperand (s : Input) : Option (Operand × Input) := do
  let (n,s) ← scanWord s
  if s.head? == some ':' then
    let s ← eat "::" s
    let (t,s) ← scanWord s
    return (.variant n t,s)
  else
    let s ← eat " " s
    let (a,s) ← scanNatural s
    return (.recCall n a,s)

def scanMy (s : Input) : Option (Stmt × Input) := do
  let s ← eat "my " s
  let (n,s) ← scanWord s
  if s.head? == some '(' then
    let s ← eat "(" s
    let (arg,s) ← scanWord s
    let s ← eat ": int) = {" s
    let (field,s) ← scanWord s
    let s ← eat ": " s
    let (callee,s) ← scanWord s
    let s ← eat " " s
    let (param,s) ← scanWord s
    let s ← eat "}\n" s
    return (.recursive ⟨n,arg,field,callee,param⟩,s)
  else
    let s ← eat " = [" s
    let (arg,s) ← scanOperand s
    let s ← eat "]." s
    let (m,s) ← scanWord s
    let s ← eat " ()\n" s
    return (.call ⟨n,arg,m⟩,s)

def scanStmt : Scan Stmt := fun s =>
  match s.head? with
  | some 'e' => scanEnum s
  | some 'r' => scanRole s
  | some 'i' => scanImpl s
  | some 'm' => scanMy s
  | _ => none

def scanRows : Nat → Nat → Scan (List (Located Stmt))
  | 0, _, _ => none
  | fuel+1, start, s => do
    let (d, t) ← scanStmt s
    let stop := start + d.spell.utf8ByteSize
    let owned : Located Stmt := ⟨⟨start,stop⟩,d⟩
    match t with
    | [] => return ([owned], [])
    | '\n' :: more@(_ :: _) =>
      let (rs,rest) ← scanRows fuel (stop+2) more
      return (owned :: rs,rest)
    | _ => none

def scanCandidate (text : String) : Option (List (Located Stmt)) := do
  let cs := text.toList
  if cs = ['\n'] then some [] else do
    let (rs,rest) ← scanRows (cs.length+1) 0 cs
    if rest = [] then some rs else none

def decodeText (text : String) : Option File := do
  let rows ← scanCandidate text
  let result : File := ⟨text,rows⟩
  if scopeCheck result then some result else none

def decodeOriginalAssociatedFile (bytes : ByteArray) : Option File := do
  let text ← String.fromUTF8? bytes
  decodeText text

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
