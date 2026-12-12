import Goal.Impl
import Normalize
import Lean.Data.Json

/-!
# dots-main の発行と Stage B の照合

固定 JSON の復号部は C778 の notes/handoff/i150-corpus/Replay.lean
198–347 行を使用する。入力の同一性は実行前に SHA-256 で検査する。
-/
open Yulang.Goal
set_option autoImplicit false
namespace DotProbe

open Lean (Json toJson)

private def arr (xs : List Json) : Json := .arr xs.toArray
private def tagged (tag : Nat) (xs : List Json := []) : Json := arr (toJson tag :: xs)
private def nat (j : Json) : Except String Nat := j.getNat?
private def parts (j : Json) : Except String (List Json) := (·.toList) <$> j.getArr?
private def invalid {α : Type} (kind : String) (j : Json) : Except String α := .error (s!"invalid {kind}: {j.compress}")
private def atFin (n : Nat) (j : Json) : Except String (Fin n) := do
  let i ← nat j
  if h : i < n then pure ⟨i,h⟩ else invalid "type parameter" j

private partial def annJson {α : Type} (name : α → Nat) : AnnotationTy α → Json
  | .param x => tagged 0 [toJson (name x)]
  | .int => toJson (1 : Nat)
  | .bool => toJson (2 : Nat)
  | .unit => toJson (3 : Nat)
  | .any => toJson (4 : Nat)
  | .never => toJson (5 : Nat)
  | .arrow x y => tagged 6 [annJson name x,annJson name y]
  | .record fs => tagged 7 [arr (fs.map (fun (l,b) => arr [toJson l,annJson name b]))]
  | .nominal n => tagged 8 [toJson n]

private partial def annRead {α : Type} (name : Json → Except String α) (j : Json) :
    Except String (AnnotationTy α) := do
  if let .ok tag := nat j then
    match tag with
    | 1 => pure .int | 2 => pure .bool | 3 => pure .unit
    | 4 => pure .any | 5 => pure .never | _ => invalid "atomic annotation" j
  else
    match ← parts j with
    | [t,a] =>
      match ← nat t with
      | 0 => .param <$> name a
      | 7 =>
        .record <$> ((← parts a).mapM fun f => do
          match ← parts f with
          | [l,x] => return (← nat l,← annRead name x)
          | _ => invalid "record annotation field" f)
      | 8 => .nominal <$> nat a
      | _ => invalid "unary annotation" j
    | [t,a,b] =>
      if (← nat t) == 6 then return .arrow (← annRead name a) (← annRead name b)
      else invalid "arrow annotation" j
    | _ => invalid "annotation" j

private def patternJson : Pattern → Json
  | .wildcard => toJson (0 : Nat)
  | .bind => toJson (1 : Nat)
  | .ctor f t a => arr [toJson f,toJson t,toJson a]

private def patternRead (j : Json) : Except String Pattern := do
  if let .ok b := nat j then
    if b == 0 then pure .wildcard else if b == 1 then pure .bind else invalid "pattern" j
  else
    match ← parts j with
    | [f,t,a] => return .ctor (← nat f) (← nat t) (← nat a)
    | _ => invalid "constructor pattern" j

private def litJson : Literal → Json
  | .int n => toJson n
  | .bool b => toJson b
  | .unit => .null

private def litRead (j : Json) : Except String Literal :=
  match j with
  | .null => .ok .unit
  | .bool b => .ok (.bool b)
  | _ => .int <$> j.getInt?

private partial def exprJson : Expr → Json
  | .var i => tagged 0 [toJson i]
  | .lit v => tagged 1 [litJson v]
  | .lam b => tagged 2 [exprJson b]
  | .app f a => tagged 3 [exprJson f,exprJson a]
  | .letE r b => tagged 4 [exprJson r,exprJson b]
  | .record fs => tagged 5 [arr (fs.map fun (l,e) => arr [toJson l,exprJson e])]
  | .field s l => tagged 6 [exprJson s,toJson l]

  | .ctor f t => tagged 7 [toJson f,toJson t]
  | .caseE s as => tagged 8 [exprJson s,arr (as.map fun (p,e) => arr [patternJson p,exprJson e])]

private partial def exprRead (j : Json) : Except String Expr := do
  match ← parts j with
  | [t,a] =>
    match ← nat t with
    | 0 => .var <$> nat a
    | 1 => .lit <$> litRead a
    | 2 => .lam <$> exprRead a
    | 5 =>
      .record <$> ((← parts a).mapM fun f => do
        match ← parts f with
        | [l,x] => return (← nat l,← exprRead x)
        | _ => invalid "record field" f)
    | _ => invalid "unary expression" j
  | [t,a,b] =>
    match ← nat t with
    | 3 => return .app (← exprRead a) (← exprRead b)
    | 4 => return .letE (← exprRead a) (← exprRead b)
    | 6 => return .field (← exprRead a) (← nat b)
    | 7 => return .ctor (← nat a) (← nat b)
    | 8 =>
      return .caseE (← exprRead a) (← (← parts b).mapM fun f => do
        match ← parts f with
        | [l,x] => return (← patternRead l,← exprRead x)
        | _ => invalid "case arm" f)
    | _ => invalid "binary expression" j
  | _ => invalid "expression" j

private def envJson (env : Env) : Json :=
  arr [arr (env.locals.map fun s => arr [toJson s.parameters,annJson Fin.val s.body]),
    arr (env.enums.map fun e => arr (e.constructors.map fun as => arr (as.map (annJson Empty.elim))))]

private def envRead (j : Json) : Except String Env := do
  match ← parts j with
  | [s,e] =>
    let locals ← (← parts s).mapM fun x => do
      match ← parts x with
      | [count,a] =>
        let n ← nat count
        return ⟨n,← annRead (atFin n) a⟩
      | _ => invalid "signature" x
    let enums ← (← parts e).mapM fun x => do
      let cs ← (← parts x).mapM fun args => do
        (← parts args).mapM (annRead fun a => invalid "closed annotation parameter" a)
      pure ⟨cs⟩
    return ⟨locals,enums⟩
  | _ => invalid "environment" j

private structure Row where
  mode : Nat
  i : Nat
  j : Nat
  k : Nat
  env : Env
  term : Expr

private def rowAt (envs : Array Env) (terms : Array Expr) (l : Json) : Except String Row := do
  match ← parts l with
  | [m,i,j,k,e,t] =>
    let some env := envs[← nat e]? | invalid "environment index" e
    let some expr := terms[← nat t]? | invalid "AST index" t
    return ⟨← nat m,← nat i,← nat j,← nat k,env,expr⟩
  | _ => invalid "row" l

private def snapshotRead (j : Json) : Except String (Array Row) := do
  match ← parts j with
  | [e,t,r] =>
    let envs ← (← e.getArr?).mapM envRead
    let terms ← (← t.getArr?).mapM exprRead
    (← r.getArr?).mapM (rowAt envs terms)
  | _ => invalid "snapshot" j


/-- Replay.choosePacket と同じ順で判定前の候補を取り出す。 -/
private def candidate (env : Env) (term : Expr) : Option Scheme :=
  (Lexical.generate env term).orElse (fun _ => do
    let p ← (MixedMono.lexicalEmission env term).result
    if p.needs.isEmpty then some ⟨MixedMono.bodyWidth env term,p.bounds,p.body⟩ else none)

mutual
  private def ty {n : Nat} {p : Polarity} : Ty (Fin n) p → String
    | .param i => s!"x{i.val}"
    | .any => "any"
    | .never => "never"
    | .int => "int"
    | .bool => "bool"
    | .unit => "unit"
    | .nominal i => s!"N{i}"
    | .arrow a b => "(" ++ ty a ++ " → " ++ ty b ++ ")"
    | .inter a b => "(" ++ ty a ++ " ∩ " ++ ty b ++ ")"
    | .union a b => "(" ++ ty a ++ " ∪ " ++ ty b ++ ")"
    | .record fs => "{" ++ String.intercalate ", " (fields fs) ++ "}"
  private def fields {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List String
    | .nil => []
    | .cons i t ts => s!"{i}:{ty t}" :: fields ts
end

private def showRow {n : Nat} : Bound (Fin n) → String
  | .subtype a b => ty a ++ " <: " ++ ty b
  | .accepts a b => ty a ++ " accepts " ++ ty b

private def render (s : Scheme) :=
  (s.parameters, s.bounds.map showRow, ty s.body)

/-! ## パネルに現れた二種類の障害を別々に検査する

まず左辺の最外の和だけを分ける。その後も先頭の部分型行だけが
発行形を外れるとき、途中に新しい producer を一つ挟む。
一般の深い位置は扱わず、変更後も必ず形を再検査する。
-/
/-- 先頭の部分型行に新しい中間変数を置き、それ以外の行と本体を埋め込む。 -/
def bridgeFirst (s : Scheme) : Scheme :=
  match s.bounds with
  | .subtype a b :: rest =>
    let z := Fin.last s.parameters
    let move := fun (i : Fin s.parameters) => i.castSucc
    let lift := fun (p : Polarity) i => Ty.param (move i) (p := p)
    ⟨s.parameters + 1,
      .subtype (a.subst lift) (.param z) ::
      .subtype (.param z) (b.subst lift) :: rest.map (Apply.mapBound move),
      s.body.subst lift⟩
  | _ => s

/-- 左辺の和を開き、形が足りない場合だけ先頭の部分型行を二つに分ける。 -/
def repair (s : Scheme) : String × Scheme :=
  let u := ProducerBranchBounds.proposalView s
  if StageB.EmittedShape u then ("union",u) else ("bridge",bridgeFirst u)

private def inspect (key tag : String) (e : Expr) (ok : Bool) (s : Scheme)
    (shapeOnly : Bool) : IO Unit := do
  let shape := decide (StageB.EmittedShape s)
  let ans := if shapeOnly then none else some (StageB.decideScheme s)
  let outcome := match ans with | none => "-" | some b => toString b
  IO.println s!"DATA,{key},{tag},{ok},{shape},{outcome},{s.parameters},{s.bounds.length}"
  if !shape && !shapeOnly then
    let (kind,normalized) := repair s
    let valid := decide (StageB.EmittedShape normalized)
    IO.println s!"FIX,{key},{tag},{kind},{valid},{StageB.decideScheme normalized}"
  if !shape || ans == some (!ok) then
    let bad := s.bounds.zipIdx.filter fun (b,_) => !(StageB.view b).check
    let rows := if bad.isEmpty then s.bounds.zipIdx else bad
    for (b,i) in rows do
      IO.println s!"ROW,{key},{tag},{(exprJson e).compress},#{i} {showRow b}"
    if rows.isEmpty then IO.println s!"ROW,{key},{tag},{(exprJson e).compress},[]"

private def inspectTotal (key tag : String) (_ : Expr) (ok : Bool) (s : Scheme)
    (_ : Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  let ans := totalDecision s
  let stop ← IO.monoNanosNow
  let norm := normalize s
  let shape := decide (StageB.EmittedShape norm)
  let old := decide (StageB.EmittedShape s)
  IO.println s!"TOTAL,{key},{tag},{ok},{eligible s},{old},{shape},{ans},{stop-start}"

private def measure (idx : Nat) (r : Row) (shapeOnly total : Bool) : IO Unit := do
  let key := s!"{idx},{r.mode},{r.i},{r.j},{r.k}"
  let result := Impl.infer r.env r.term
  let pre := candidate r.env r.term
  let ok := result.isOk
  let tag := match result, pre with
    | .ok s, some p => if render s == render p then "same" else "different"
    | .ok _, none => "onlyReturn"
    | .error _, some _ => "onlyPre"
    | .error _, none => "neither"
  IO.println s!"INPUT,{key},{ok},{tag}"
  (← IO.getStdout).flush
  let inspect := if total then inspectTotal else inspect
  if let some p := pre then inspect key "pre" r.term ok p shapeOnly
  if let .ok s := result then
    if tag != "same" then inspect key "returned" r.term ok s shapeOnly

/-- 固定パネルの半開区間を測る。添字は 0 始まり。 -/
def run (args : List String) : IO Unit := do
  if args == ["nested"] then
    let e := Expr.lam (.app (.var 0) (.record [(0,.lam (.record [(0,.var 0),(1,.var 0)]))]))
    measure 0 ⟨0,0,0,0,⟨[],[]⟩,e⟩ false true
    return
  let path :: args := args | throw (IO.userError "inputs.json [start end [shape]]")
  let rows ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= snapshotRead)
  unless rows.size == 2818 do throw (IO.userError "unexpected corpus size")
  let lo := (args[0]?.bind String.toNat?).getD 0
  let hi := (args[1]?.bind String.toNat?).getD rows.size
  for i in [lo:hi] do
    let some r := rows[i]? | throw (IO.userError "invalid index")
    measure i r (args[2]? == some "shape") (args[2]? == some "total")
  IO.println s!"DONE,{lo},{hi}"

end DotProbe

/-- コーパスの計測を開始する。 -/
def main := DotProbe.run
