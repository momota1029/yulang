import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Prefix598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRoundtrip596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span Located Head Operand word quoted)
open S1.File596

/-- The first where is stored in the unchanged S1/S3 data; only the
second is new. Both sites are measured on the original row. -/
structure Row where
  base : Stmt
  second : Option Where := none
  deriving DecidableEq, Repr

def Row.clauses (r : Row) : List Where :=
  match r.base with
  | .impl d => d.whereClause.toList ++ r.second.toList
  | _ => []

def Row.spell (r : Row) : String :=
  match r.base with
  | .impl d => implLead d ++ implWherePrefix d ++
    (r.second.map (fun w => whereText w ++ "\n    ")).getD "" ++
    implOutPrefix d ++ bodyLead d ++ quoted d.body
  | _ => r.base.spell

def Row.body (r : Row) (s : Span) (d : Impl) : Span :=
  spanAt s (implLead d ++ implWherePrefix d ++
    (r.second.map (fun w => whereText w ++ "\n    ")).getD "" ++ implOutPrefix d ++ bodyLead d) (quoted d.body)

def Row.whereSite (r : Row) (s : Span) (ix : Bool) : Option (Where × Span) := do
  let .impl d := r.base | none
  let w ← if ix then r.second else d.whereClause
  let lead := if ix then implLead d ++ implWherePrefix d else implLead d
  return (w, spanAt s lead (whereText w))

def Row.ordinalOutputSpan (r : Row) (s : Span) (d : Impl) (o : Output) : Span :=
  spanAt s (implLead d ++ implWherePrefix d ++
    (r.second.map (fun w => whereText w ++ "\n    ")).getD "" ++ "type " ++ o.name ++ " = ") o.rhs.spell

structure File2 where
  rows : List (Located Row)
  deriving DecidableEq, Repr

def File2.render (f : File2) : String :=
  String.intercalate "\n\n" (f.rows.map (fun x => x.value.spell)) ++ "\n"

def File2.base (f : File2) : File :=
  ⟨f.render,f.rows.map fun r => ⟨r.span,r.value.base⟩⟩

def layout : Nat → List (Located Row) → Bool
  | _, [] => true
  | n, r::rs =>
    let stop := n + r.value.spell.utf8ByteSize
    r.span == ⟨n,stop⟩ && layout (stop+2) rs

def syntaxImpl (f : File2) (r : Row) (d : Impl) : Bool :=
  word d.receiver && word d.arg && d.receiver != d.arg &&
  d.body.toList.all inBody &&
  (roles f.base).any (fun x => x.name == d.role && x.method == d.method &&
    x.out == d.output.map Output.name) &&
  (match d.head with | .named n => (enumNames f.base).contains n | .list v => word v) &&
  (r.second.isNone || d.whereClause.isSome) &&
  r.clauses.all (scopedWhere f.base d) &&
  (match d.output with
   | none => r.clauses.isEmpty
   | some o => o.name == "out" && match o.rhs with
      | .named n => (enumNames f.base).contains n
      | .outVar x => r.clauses.any (fun w => w.expected == .outVar x))

/-- Lexical/binding domain only. No unique impl or expected output
equals the actual output is required here. -/
def grammar2 (f : File2) : Bool :=
  decide ((enumNames f.base).Nodup ∧ ((roles f.base).map Role.name).Nodup ∧
    (valueNames f.base).Nodup) &&
  f.rows.zipIdx.all (fun (x,i) => match x.value.base with
    | .impl d => syntaxImpl f x.value d
    | .recursive _ => x.value.second.isNone && scopedStmt f.base i x.value.base
    | _ => x.value.second.isNone && scopedStmt f.base i x.value.base)

def Canonical (b : ByteArray) (f : File2) : Prop :=
  b = f.render.toByteArray ∧ layout 0 f.rows = true ∧ grammar2 f = true

instance (b : ByteArray) (f : File2) : Decidable (Canonical b f) := by
  unfold Canonical
  infer_instance

def ActualGroundCall (f : File2) (q : Nat) (c : Call) (e : Nat) : Prop :=
  CallAt f.base q c ∧ ∃ n tag, c.operand = .variant n tag ∧ atStmt f.base e = some (.enum n tag)

def scanImpl2 (s : Input) : Option (Row × Input) := do
  let s ← eat "impl " s
  let (n,s) ← scanWord s
  let s ← eat " " s
  let (hd,s) ← scanHead s
  let s ← eat ":\n    " s
  let (w,s) ← scanWhere s
  let (w₂,s) ← scanWhere s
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
  return (⟨.impl ⟨n,hd,w,o,r,m,a,body⟩,w₂⟩,s)

def scanRow2 (s : Input) : Option (Row × Input) := do
  if s.head? == some 'i' then scanImpl2 s else
    let (b,t) ← scanStmt s
    return (⟨b,none⟩,t)

def scanRows2 : Nat → Nat → Scan (List (Located Row))
  | 0, _, _ => none
  | fuel+1, start, s => do
    let (r,t) ← scanRow2 s
    let stop := start + r.spell.utf8ByteSize
    let owned : Located Row := ⟨⟨start,stop⟩,r⟩
    match t with
    | [] => return ([owned], [])
    | '\n' :: more@(_ :: _) =>
      let (rest,eof) ← scanRows2 fuel (stop+2) more
      return (owned :: rest,eof)
    | _ => none

def scanDocument (text : String) : Option (List (Located Row) × Input) :=
  let cs := text.toList
  if cs = ['\n'] then some ([],[]) else scanRows2 (cs.length+1) 0 cs

def decode (b : ByteArray) : Option File2 := do
  let text ← String.fromUTF8? b
  let (rows,rest) ← scanDocument text
  let f : File2 := ⟨rows⟩
  if rest = [] ∧ Canonical b f then some f else none

theorem decoded_is_canonical {b : ByteArray} {f : File2} (h : decode b = some f) :
    Canonical b f := by
  cases ht : String.fromUTF8? b with
  | none => simp [decode, ht] at h
  | some t =>
    cases hs : scanDocument t with
    | none => simp [decode, ht, hs] at h
    | some pair =>
      obtain ⟨rs,tail⟩ := pair
      by_cases hc : tail = [] ∧ Canonical b ⟨rs⟩
      · simp [decode, ht, hs, hc] at h
        exact h ▸ hc.2
      · simp [decode, ht, hs, hc] at h

theorem decode_of_scanned_canonical {b : ByteArray} {f : File2}
    (canon : Canonical b f) (scanned : scanDocument f.render = some (f.rows,[])) :
    decode b = some f := by
  obtain ⟨eq,lyt,grammar⟩ := canon
  have valid : Canonical f.render.toByteArray f := ⟨rfl,lyt,grammar⟩
  have structureEq : File2.mk f.rows = f := by cases f; rfl
  rw [eq,decode,S1.string_from_its_own_bytes]
  simp only [Option.bind_eq_bind,Option.bind_some,scanned]
  simp [structureEq,valid]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
