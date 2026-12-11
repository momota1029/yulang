import Goal.Impl
import Goal.FiniteTypeSyntax
import Lean.Data.Json

/-! Frozen I-150 **replacement** panel and I-152 no-emission proof.
The JSON snapshot is the test input; the historical generator checks identity.
Run from goal/: lake env lean --trust=0 -DwarningAsError=true --run
  ../notes/handoff/i150-corpus/Replay.lean ../notes/handoff/i150-corpus/inputs.json [chunk]
-/

open Yulang.Goal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

namespace Yulang.Goal.I150Replay

def values : List Literal := [.int 17, .bool true, .unit]
def litAt (i : Nat) : Expr := .lit (values[i % 3]?.getD .unit)

def domainAt {α : Type} (i : Nat) : AnnotationTy α :=
  match i % 6 with
  | 0 => .int | 1 => .bool | 2 => .unit | 3 => .any
  | 4 => .never | _ => .record [(0,.int)]

def resultAt {α : Type} (i : Nat) : AnnotationTy α :=
  match i % 7 with
  | 0 => .never | 1 => .int | 2 => .bool
  | 3 => .record [(0,.int),(1,.arrow .int .never)]
  | 4 => .arrow .int .never | 5 => .arrow .any .bool
  | _ => .record [(0,.arrow .int .never)]

def clusterEnv (i j k : Nat) : Env := ⟨
  [⟨0,.arrow (domainAt i) (resultAt j)⟩,
   ⟨0,.record [(0,.arrow (domainAt j) (resultAt (i+k))),
              (k+2,.arrow .any .never)]⟩,
   ⟨0,.never⟩,
   ⟨0,domainAt k⟩,
   ⟨1,.arrow (.param 0) (.param 0)⟩],
   [⟨[[.int],[],[.never]]⟩]⟩

def source (mode i j k : Nat) : Expr :=
  let a := litAt (j + k/5)
  let b := litAt (i + 1)
  let src := .app (.var 0) a
  let wrapped := .app (.field (.var 1) 0) b
  let shape := k % 13
  match mode, shape with
  | 0,0 => src
  | 0,1 => .app src b
  | 0,2 => .field src 0
  | 0,3 => .app (.field src (j%2)) b
  | 0,4 => .app (.var 0) (.field (.var 1) 0)
  | _,0 => .lam (.record [(0,.app (.var 0) a),(k+7,.app (.var 1) b)])
  | _,1 => .lam (.record [(0,.app (.var 0) (.var 0)),(k+7,.app (.var 1) b)])
  | _,2 => .lam (.app (.field (.var 0) (j%2)) (.app (.var 1) b))
  | _,3 => .lam (.app (.field (.var 2) (if i%2=0 then 0 else k+2)) (.var 0))
  | _,4 => .app (.lam (.field (.app (.var 0) b) (j%2))) (.var (if i%2=0 then 2 else 0))
  | _,5 => .lam (.app (.app (.var 0) a) (.var (if i%2=0 then 3 else 1)))
  | _,6 => .app (.lam (.record [(0,.app (.var 0) a),(k+7,.app (.var 0) b)])) (.var (if i%2=0 then 2 else 0))
  | _,7 => .lam (.letE (.app (.var 1) a) (.app (.var 0) b))
  | _,8 => .app (.caseE (.lit .unit) [(.wildcard,.var 0),(.wildcard,.field (.var 1) 0)]) a
  | _,9 => .letE (.record [(0,.lam (.var 0))]) (.app (.field (.var 0) 0) src)
  | _,10 => .lam (.app (.var 0) (.caseE (.lit .unit) [(.wildcard,a),(.wildcard,b)]))
  | _,11 => .lam (.app (.field (.app (.var 1) (.var 0)) (j%2)) b)
  | _,_ => .app (.var 4) (.field wrapped 1)


private def hasCall {p : Polarity} (t : Ty Empty p) : Prop :=
  Probe.holdsAt CastTable.empty 0 t (.call .never .trivial)

private def NoncallExpr (_enums : List EnumDecl) (ctx : List Binding)
    (e : Expr) {p : Polarity} (t : Ty Empty p) : Prop :=
  match e with
  | .record _ => ¬ hasCall t
  | .var 0 => (∃ fs captured, ctx[0]? = some (.poly (.record fs) captured)) → ¬ hasCall t
  | _ => True

private def NoncallBinding (b : Binding) {p : Polarity} (t : Ty Empty p) : Prop :=
  (∃ fs captured, b = .poly (.record fs) captured) → ¬ hasCall t

private theorem noncall_derived {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    NoncallExpr enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun c e {_} t _ => NoncallExpr enums c e t)
    (motive_2 := fun b {_} t _ => NoncallBinding b t)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro _ scope i b typ found _ ih
    cases i with
    | zero =>
      rintro ⟨fs, captured, h⟩
      exact ih ⟨fs,captured,Option.some.inj (found.symm.trans h)⟩
    | succ _ => trivial
  case record =>
    intro _ _ _ _ _
    exact fun h => h
  case subsume =>
    intro _ term src dst _ lower ih
    have back : hasCall dst → hasCall src :=
      ConstraintLanguage.subtype_keeps_empty_observations lower _ _
    cases term with
    | record _ => exact fun call => ih (back call)
    | var i => cases i <;> first | exact fun eq call => ih eq (back call) | trivial
    | _ => trivial
  case check =>
    intro _ term src dst _ fits ih
    have back : hasCall dst → hasCall src := fits _ _
    cases term with
    | record _ => exact fun call => ih (back call)
    | var i => cases i <;> first | exact fun eq call => ih eq (back call) | trivial
    | _ => trivial
  case mono =>
    intro _ ⟨_,_,h⟩
    cases h
  case parameter =>
    intro _ _ _ _ ⟨_,_,h⟩
    cases h
  case signature =>
    intro _ _ _ ⟨_,_,h⟩
    cases h
  case poly =>
    intro _ _ _ e _ ih ⟨fs,c,h⟩
    cases h
    exact ih

private def AppView (enums : List EnumDecl) (ctx : List Binding) (e : Expr) : Prop :=
  match e with
  | .app fn arg => ∃ (d : Demand) (u : MonoTy),
      LocalTyping enums ctx fn (.arrow d u : MonoTy) ∧ LocalTyping enums ctx arg d
  | _ => True

private theorem application_view {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    AppView enums ctx e := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} _ _ => AppView enums scope e)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case app => intro _ _ _ _ _ fn arg _ _; exact ⟨_,_,fn,arg⟩
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih

/-- Regardless of the input environment and the two other subexpressions,
a record bound at index zero cannot itself serve as the inner function.
Both the frozen value and monomorphic let rules are accounted for. -/
theorem nested_call_of_let_record_not_typable
    (env : Env) (fields : List (Nat × Expr)) (outer argument : Expr) (out : MonoTy) :
    ¬ Typing env (.letE (.record fields) (.app outer (.app (.var 0) argument))) out := by
  intro typed
  obtain ⟨_,_,_,nested⟩ := application_view (BoundlessLet.body_in_value_scope _ _ _ _ typed)
  obtain ⟨d,u,bad,_⟩ := application_view nested
  have call : hasCall (.arrow d u : MonoTy) := by
    cases u <;> first | exact ⟨True.intro,True.intro⟩ | next name => exact name.elim
  exact noncall_derived bad ⟨fields,_,rfl⟩ call

def choosePacket (env : Env) (term : Expr) : Option Scheme :=
  (Lexical.generate env term).orElse (fun _ => do
    let p ← (MixedMono.lexicalEmission env term).result
    if p.needs.isEmpty then some ⟨MixedMono.bodyWidth env term,p.bounds,p.body⟩ else none)

def truth : Option Bool → String
  | none => "-"
  | some true => "T"
  | some false => "F"

def checkRow (mode i j k : Nat) (env : Env) (term : Expr) : String :=
  let result := Impl.infer env term
  let ok := match result with | .ok _ => true | .error _ => false
  let packet := match result with | .ok s => some s | .error _ => choosePacket env term
  let rootFast := (Impl.inferFast env term).isOk
  let rootLexical := !rootFast && (AliasRoutes.certifiedLexical env term).isSome
  let (kind,exact,common,ground,arc,prepared) := match packet with
  | none => (if ok then "O" else "X","-","-","-",false,"-")
  | some s =>
    let exactGraph := LexicalWitness.exactGraph s
    let common := ConstraintLanguage.checkWrittenOutputGraph s
    let pre := ConstraintLanguage.prepareOutputDecision s
    let reads := (ConstraintLanguage.readOutputNetwork pre).isSome
    let signed := (ConstraintLanguage.SignedPressure.decideDirect pre).orElse
      (fun _ => ConstraintLanguage.SignedPressure.decide s)
    let norm := GraphNormalize.working s
    let rest := norm.map (fun r => (GroundedPort.groundToQuiescence r))
    let decided := GraphNormalize.decision s
    let kind := if ok then
      if rootFast then "D" else if !rootLexical then "O"
      else if reads then "C" else if signed == some true then "S"
      else if common == some true then "C" else if exactGraph == some true then "E"
      else if decided == some true then "G" else "L"
      else match LexicalWitness.inspect s with | .inl false => "N" | .inr false => "?" | _ => "M"
    (kind,truth exactGraph,truth common,truth (norm.bind GraphNormalize.groundedDecision),
      (rest.map FiniteRecordNetwork.hasGroundCallArc).getD false, truth decided)
  s!"ROW,{mode},{i},{j},{k},{ok},{kind},{exact},{common},{ground},{arc},{prepared}"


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

private def sourceRow (mode i j k : Nat) := (clusterEnv i j k,source mode i j k)

private def dump : IO Unit := do
  for (mode,ni,nj,nk) in [(0,7,8,5),(1,7,9,26),(2,6,6,25)] do
    for i in [:ni] do
      for j in [:nj] do
        for k in [:nk] do
          let (e,t) := sourceRow mode i j k
          IO.println (arr [toJson mode,toJson i,toJson j,toJson k,envJson e,exprJson t]).compress

private def proofShape : Expr → Bool
  | .letE (.record _) (.app _ (.app (.var 0) _)) => true
  | _ => false

/-- This classifier needs only the syntax, not the inference verdict. -/
theorem proofShape_refutes (e : Expr) (hasShape : proofShape e = true) (env : Env) (t : MonoTy) :
    ¬ Typing env e t := by
  unfold proofShape at hasShape
  split at hasShape
  · exact nested_call_of_let_record_not_typable _ _ _ _ _
  · cases hasShape

/-- The two recurring rejection positions are the same scoped error for all
environments, not failures of the saturating candidate check. -/
theorem source_record_call_refutes (mode i j k : Nat) (nonzero : mode ≠ 0)
    (shape : k % 13 = 9) (env : Env) (out : MonoTy) :
    ¬ Typing env (source mode i j k) out := by
  cases mode with
  | zero => exact False.elim (nonzero rfl)
  | succ m =>
    simpa [source,shape] using
      nested_call_of_let_record_not_typable env [(0,.lam (.var 0))]
        (.field (.var 0) 0) (litAt (j + k/5)) out

private def panelKeys : List (Nat × Nat × Nat × Nat) :=
  [(0,7,8,5),(1,7,9,26),(2,6,6,25)].flatMap fun (m,ni,nj,nk) =>
    (List.range ni).flatMap fun i =>
      (List.range nj).flatMap fun j =>
        (List.range nk).map fun k => (m,i,j,k)

private def expectedNoEmissionShape (m k : Nat) : Bool := m != 0 && k % 13 == 9

theorem shape_count_on_fixed_keys :
    (panelKeys.filter fun (m,_,_,k) => expectedNoEmissionShape m k).length = 198 := by
  decide

private def sameInput (r : Row) : Bool :=
  let (e,t) := sourceRow r.mode r.i r.j r.k
  (envJson e).compress == (envJson r.env).compress && (exprJson t).compress == (exprJson r.term).compress

private def replay (path : String) (chunk : Option Nat) : IO Unit := do
  let raw ← IO.FS.readFile path
  let checked := Json.parse raw >>= snapshotRead
  let rows ← IO.ofExcept checked
  unless rows.toList.map (fun r => (r.mode,r.i,r.j,r.k)) == panelKeys && rows.all sameInput do
    throw (IO.userError "The snapshot differs from the C756/C757 replacement inputs.")
  for idx in [:rows.size] do
    let some r := rows[idx]? | throw (IO.userError "snapshot index is out of range")
    if chunk.isNone || chunk == some (idx / 600) then
      let verdict := checkRow r.mode r.i r.j r.k r.env r.term
      IO.println verdict
      let noEmission := (verdict.splitOn ",")[6]? == some "X"
      let proved := proofShape r.term
      if noEmission || proved then
        IO.println s!"NO-EMISSION,{r.mode},{r.i},{r.j},{r.k},{noEmission},{proved},{expectedNoEmissionShape r.mode r.k}"

def run (args : List String) : IO Unit :=
  match args with
  | ["dump"] => dump
  | [path] => replay path none
  | [path,n] => replay path n.toNat?
  | _ => throw (IO.userError "usage: Replay.lean dump | <snapshot.json> [chunk 0..4]")

#print axioms nested_call_of_let_record_not_typable
#print axioms proofShape_refutes
#print axioms source_record_call_refutes
#print axioms shape_count_on_fixed_keys
end Yulang.Goal.I150Replay

def main (args : List String) : IO Unit := Yulang.Goal.I150Replay.run args
