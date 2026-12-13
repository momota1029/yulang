import Fresh.UnionProgramBridge
import Fresh.UnionNumericProgram
import Fresh.UnionIntegerCase
import Fresh.EffectRoleRequirements
import Fresh.HandlerExport
import Fresh.UnionAnnotation
import Fresh.Initialization
import Fresh.UnionCapturedProgram
import Lean.Data.Json

/-! Compare the two branch syntaxes with the same resolved term. Include
    rejected declarations and calls as well as observations at several depths. -/
namespace Fresh.Interval.UnionFlow.Export
open Lean (Json toJson)

def outcome : Outcome → Json
  | .ok (.num n) => Json.mkObj [("Num",toJson (toString n))]
  | .ok (.rat q) => Json.mkObj [("Rat",toJson [toString q.num,toString q.den])]
  | .ok (.float v) => Json.mkObj [("Float",toJson (Yulang.Binary64.toWord v).val)]
  | .ok (.bit b) => Json.mkObj [("Bit",toJson b)]
  | .ok (.text t) => Json.mkObj [("Text",toJson t)]
  | .abort msg => Json.mkObj [("Abort",toJson msg)]
  | .timeout => .str "Timeout"
  | .stuck => .str "Stuck"

def label : Base → String
  | .int => "int"
  | .str => "str"
  | .rat => "rat"
  | .float => "float"
  | .bool => "bool"

def shape (t : Base → Bool) : String :=
  match (canonical (atoms.filter t)).map label with
  | [] => "never"
  | parts => String.intercalate " | " parts

def entry (r : Specialize.Record) :=
  let output := match (canonical r.returns).map label with
    | [] => "never"
    | types => String.intercalate " | " types
  Json.arr #[toJson r.pc,toJson output,toJson r.calls]

open Fresh.Effect.Branch.Machine.Export (mark pat value) in
open Fresh.Effect.Branch.Machine.Export renaming tag → wireTag in
def token {n : Nat} : Action.Tape.Token n → Json
  | .lit v => wireTag "Lit" (value v)
  | .read i => wireTag "Read" (toJson i)
  | .seq => .str "Seq"
  | .tag s => wireTag "Tag" (toJson s)
  | .zero => .str "Zero"
  | .send m b => wireTag "Send" (toJson (mark m,b != 0))
  | .resume i r => wireTag "Resume" (toJson (i,r))
  | .resumeVar i j => wireTag "ResumeVar" (toJson (i,j))
  | .cases b => wireTag "Cases" (toJson b)
  | .install ops vals => wireTag "Install" (toJson (ops,vals))
  | .arm m p g more => wireTag "Arm" (.arr #[toJson (m.map mark),pat p,toJson g,toJson more])

-- The outer code uses different traversal orders in the two formats.
-- Rebuild the shared bodies, then compare handler arrays in program order.
def actions (i : Nat) : Code → List (Nat × Json) → List (Nat × Json)
  | .action (some p) k,t =>
    let h := Specialize.Flat.freeze p
    (i,Json.mkObj [("fuel",toJson h.fuel),("code",toJson (h.items.map token))]) :: actions i k t
  | .save _ b k,t => actions i b (actions i k t)
  | .test a b k,t => actions i a (actions i b (actions i k t))
  | .ret,t | .stop,t => t
  | .push _ k,t | .action none k,t | .load _ k,t | .call _ k,t
  | .op _ k,t | .index _ k,t | .cast _ k,t | .display k,t => actions i k t

def reportCase (src : String) (fuel : Nat) (rejection : Option Json)
    (ty : Option String) (samples entries : Array Json) (handlers : List (Nat × Json))
    (captures : Option (Nat × Array (Nat × Json)) := none) :=
  IO.println (Json.mkObj [("entries",.arr entries),("source",toJson src),("ty",toJson ty),
    ("samples",.arr samples),("handlers",toJson handlers),("fuel",toJson fuel),
    ("rejection",toJson rejection),("captures",toJson captures)]).compress

def compareProgram (src : String) (program : Tail.Package 0) (fuel : Nat)
    (rejection : Option Json := none) : IO Unit := do
  let emit := reportCase src fuel rejection
  let built := program.compile
  let inferred := program.withHeads (fun _ => ⟨0,#[]⟩)
  if inferred.isSome != built.packed.isSome then throw (IO.userError src)
  let some c := program.resolve | do
    if built.packed.isSome || rejection.isNone then throw (IO.userError src)
    return ← emit none #[] #[] []
  let m := program.lower c
  let d := m.defs
  let names := m.names
  let report := m.build 0 .bool
  let code := report.program
  let other := ((Module.mk names.reverse d).build 0 .bool).program
  if code.map (shape ·.returns) != other.map (shape ·.returns) then throw (IO.userError src)
  let mut samples := #[]
  let mut entries := #[]
  let mut handlers := []
  if built.pops != report.pops then throw (IO.userError src)
  if let some p := code then
    if rejection.isSome then throw (IO.userError src)
    let some file := built.packed | throw (IO.userError src)
    let some image := Specialize.unpack file | throw (IO.userError src)
    let table := Specialize.load image
    let tagged := Returns.load (inferred.getD [])
    for i in names do
      for a in atoms do
        let k := Specialize.key i a
        let expected := (table.read k).map fun x => (Returns.Kind.scalar,[(0,x.returns)])
        if (tagged.read k).map (fun x => (x.kind,x.outputs)) != expected then
          throw (IO.userError src)
    entries := (file.entries.map entry).toArray
    let some bodies := Specialize.readBodies file.bodies | throw (IO.userError src)
    handlers := bodies.flatMap fun (i,c) => actions i c []
    let some main := table.read (Specialize.key 0 .bool) | throw (IO.userError src)
    if main.returns != atoms.filter p.returns then throw (IO.userError src)
    for n in [0,1,2,3,4,7,12] do
      let v := program.reference c n 0 (.bit false)
      if v != run d n 0 (.bit false) then throw (IO.userError src)
      if v != drive p.code n 0 (.bit false) then throw (IO.userError src)
      if v != (Returns.drive tagged n 0 (.bit false)).unbox then throw (IO.userError src)
      if v != Specialize.drive table n (Specialize.key 0 .bool) (.bit false) then
        throw (IO.userError src)
      samples := samples.push (toJson (n,outcome v))
  else if built.packed.isSome then throw (IO.userError src)
  emit (code.map fun p => shape p.returns) samples entries handlers

def sample (src : String) (d : Defs) (names : List Nat)
    (fuel : Nat := 65536) (rejection : Option Json := none) : IO Unit :=
  compareProgram src (Module.mk names d).asPackage fuel rejection

def choices (i : Nat) : List (String × Expr) :=
  [("\"ok\"",.lit i (.text "ok")), ("1",.lit i (.num 1)),
   ("id false",.call i 1 (.lit (i+1) (.bit false))),
   ("builtin::abort \"bad\"",.abort i (.lit (i+1) (.text "bad"))),
   ("builtin::abort 1",.abort i (.lit (i+1) (.num 1))),
   ("\"%{b}\"",.display i (.read 5))]

def parity (i f : Nat) (done : Expr) : Def :=
  ⟨i,.branch (i+1) (.binary (i+2) .eq (.read i) (.lit (i+3) (.num 0))) done
      (.call (i+4) f (.binary (i+5) .sub (.read i) (.lit (i+6) (.num 1))))⟩

namespace Methods
open Fresh.Effect (Key raw)
open Fresh.Effect.Branch (Term)
open Fresh.Effect.Branch.Method (Body Source Scope)

def definitions : String :=
  "act ask:\n    our run(x: [ask] _) = catch x:\n" ++
  "        ask::choose true, k -> k(7)\n        v -> v\n" ++
  "    our finish(x: [_] _) = catch x:\n        choose b, _ -> 8\n" ++
  "    our choose: bool -> int\n    our flag(x: [ask] _) = catch x:\n" ++
  "        choose b, _ -> b\n" ++
  "act other:\n    our choose: bool -> int\n" ++
  "    our finish(x: [other] _) = catch x:\n        choose b, _ -> 9\n"

def choose : Key := ⟨0,0⟩
def first : Body 0 :=
  ⟨.only [0],.cons choose (some true) (.resume 0 7) none .nil,
    .cons .bind (.var 0) none .nil⟩
def finish : Body 0 := ⟨.glob,.cons choose none (.lit (.int 8)) none .nil,.nil⟩
def flag : Body 0 := ⟨.only [0],.cons choose none (.var 0) none .nil,.nil⟩
def outer : Body 0 := ⟨.only [1],.cons ⟨1,0⟩ none (.lit (.int 9)) none .nil,.nil⟩

def scope (name : Nat) : Scope 0 :=
  ⟨name,fun _ _ => [],⟨[],fun _ _ => none⟩,
    fun p m => match p,m with
      | 0,0 => some 0
      | 0,1 => some 1
      | 0,2 => some 2
      | 1,1 => some 3
      | _,_ => none,
    fun d => [first,finish,flag,outer][d]?⟩

def request (b : Bool) : Term 0 := .send (raw choose) b

def chain (x : Term 0) :=
  ((Source.action x).apply (.dot (scope 0))).apply (.dot (scope 1))

def recursive (s : String) (x : Source 0) (steps : Nat) : IO Unit :=
  sample (definitions ++ "my f n = if n == 0: (" ++ s ++ ") else: f (n - 1)\nf 2")
    (fun | 0 => ⟨0,.call 1 1 (.lit 2 (.num 2))⟩
         | _ => parity 3 1 (.action 10 (Action.prepare steps x))) [0,1] steps

def rejected (s : String) (x : Source 0) (cause : Json) : IO Unit :=
  sample (definitions ++ s) (fun _ => ⟨0,.action 1 (Action.prepare 80 x)⟩) [0] 80 (some cause)

def compare : IO Unit := do
  let pair := Expr.binary 1 .add (.action 2 (Action.prepare 80 (chain (request true))))
    (.action 3 (Action.prepare 80 ((Source.action (.send (raw ⟨1,0⟩) false)).apply (.dot (scope 1)))))
  sample (definitions ++ "((ask::choose true).run.finish) + ((other::choose false).finish)")
    (fun _ => ⟨0,pair⟩) [0] 80
  let sends := List.replicate 80 "ask::choose true"
  let block := (List.replicate 79 (request true)).foldl Term.bind (request true)
  recursive ("{" ++ String.intercalate "; " sends ++ "}.run.finish") (chain block) 2048
  for b in [true,false] do
    let send := "ask::choose " ++ toString b
    let a := Source.action (request b)
    let bit := a.apply (.dot (scope 2))
    for steps in [1,8,80] do
      recursive ("(" ++ send ++ ").run.finish") (chain (request b)) steps
      recursive ("ask::finish(ask::run (" ++ send ++ "))")
        ((a.apply (.explicit first)).apply (.explicit finish)) steps
      recursive ("{" ++ send ++ "; ask::choose true}.run.finish")
        (chain (.bind (request b) (request true))) steps
    sample (definitions ++ "my id y = y\nid ((" ++ send ++ ").flag)") (fun
      | 0 => ⟨0,.call 1 1 (.action 2 (Action.prepare 80 bit))⟩
      | _ => ⟨3,.read 3⟩) [0,1] 80
    sample (definitions ++ "((" ++ send ++ ").flag) + 1")
      (fun _ => ⟨0,.binary 1 .add (.action 2 (Action.prepare 80 bit)) (.lit 3 (.num 1))⟩) [0] 80
    rejected ("(" ++ send ++ ").run") (a.apply (.dot (scope 0)))
      (Json.mkObj [("Unhandled",toJson [0,0])])
    rejected ("(" ++ send ++ ").run.finish.run") ((chain (request b)).apply (.dot (scope 0)))
      (Json.mkObj [("Unknown",.str "run")])
    let both := "(if " ++ toString b ++ ": ask::choose true else: other::choose false)"
    let input : Source 0 := .action (.casesOf (.lit (.bit b))
      (.cons (.bit true) (request true) none
        (.cons (.bit false) (.send (raw ⟨1,0⟩) false) none .nil)))
    rejected (both ++ ".finish") (input.apply (.dot (scope 1)))
      (Json.mkObj [("Ambiguous",.str "finish")])
    recursive ("(ask::finish " ++ both ++ ").finish")
      ((input.apply (.explicit finish)).apply (.dot (scope 1))) 80

open Fresh.Effect.Branch.Method (Step)

def sequence : List (Step 0) := [.dot (scope 0),.dot (scope 1)]

def payload (i : Nat) (wrap : Term 0 → Term 0 := id) : Tail.Tree 0 :=
  .split (i+1) (.read i) (.leaf (i+2) (wrap (request true))) (.leaf (i+3) (wrap (request false)))

def loop (b : Bool) (n : Nat) (k : Key) (steps : List (Step 0)) (fuel : Nat) : Tail.Package 0 where
  names := [0,1,2,3]
  decl
    | 0 => ⟨0,.scalar (.call 1 1 (.lit 2 (.num n)))⟩
    | 1 => ⟨3,.producer 1 (.split 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
        (.jump 7 3 (.lit 8 (.bit b))) (.jump 9 2 (.binary 10 .sub (.read 3) (.lit 11 (.num 1)))))⟩
    | 2 => ⟨12,.producer 1 (.split 13 (.binary 14 .eq (.read 12) (.lit 15 (.num 0)))
        (.leaf 16 (.bind (.send (raw k) true) (request true)))
        (.jump 17 1 (.binary 18 .sub (.read 12) (.lit 19 (.num 1)))))⟩
    | _ => ⟨20,.producer 1 (payload 20)⟩
  steps := fun _ => steps
  fuel := fuel

def framed (p : Tail.Package 0) (n : Nat) (ks : List Nat) : Tail.Package 0 :=
  { p with
    names := [0,1,2,3,4]
    decl := fun
      | 0 => ⟨0,.scalar (.call 1 4 (.lit 2 (.num n)))⟩
      | 4 => ⟨24,.producer 4 (.jump 25 1 (.read 24) ks)⟩
      | i =>
        let d := p.decl i
        match d.part with
        | .producer _ t _ => ⟨d.param,.producer 4 t ks⟩
        | _ => d
    frames := fun
      | 0 => .zero
      | 1 => .next (request true)
      | _ => .cases (.cons (.bit true) (.lit (.int 17)) none
          (.cons (.bit false) (.send (raw ⟨1,0⟩) true) none .nil)) }

def continuations (src : String) (b : Bool) : IO Unit := do
  for n in [0,1,2,6] do
    let call := "(check " ++ toString n ++ ")"
    let zero := src ++ "my check n = (left n) == 0\n"
    let twice := src ++ "my check n = {left n; ask::choose true}\n"
    let choice := src ++ "my check n = if (left n) == 0: 17 else: other::choose true\n"
    let p := loop b n choose sequence 80
    compareProgram (zero ++ call ++ ".run.finish") (framed p n [0]) 80
    compareProgram (twice ++ call ++ ".run.finish") (framed p n [1]) 80
    let c := framed p n [0,2]
    compareProgram (choice ++ call ++ ".finish") {c with steps := fun _ => [.dot (scope 1)]} 80
      (some (Json.mkObj [("Ambiguous",.str "finish")]))
    compareProgram (choice ++ "(ask::finish(" ++ call ++ ".run)).finish")
      {c with steps := fun _ => [.dot (scope 0),.explicit finish,.dot (scope 1)]} 80

open Fresh.Effect.Branch (Reply)

namespace Roles
open Fresh.Effect.Branch.Method.Mixed (Catalog)
def visible (name : Nat) : Scope 0 :=
  ⟨name,fun _ _ => [],⟨[0],fun _ m => if m == 0 then some 0 else none⟩,
    fun _ m => some m,fun d =>
      [Body.mk (.only [0]) (.cons choose none (.lit (.int 42)) none .nil) .nil,
       Body.mk (.only [0]) (.cons choose none (.resume 0 0) none .nil) .nil,
       Body.mk (.only [0]) (.cons choose none (.lit (.bit false)) none .nil) .nil][d]?⟩

def catalog (ids : List Nat) : Catalog 0 :=
  ⟨(fun | .int _ => 0 | .bit _ => 1 | .tag .. => 2),
    fun _ a => if a == 0 then ids else [2],
    fun i => if i == 0 then 1 else 0,
    fun i _ => match i with
      | 0 => some (.zero (.var 0))
      | 1 => some (.var 0)
      | _ => some (.test (.var 0) (.lit (.int 23)) (.lit (.int 91)))⟩

def role := "role Decode 'a:\n    type value\n    our a.decode: value\n"
def bitImpl := "impl Decode int:\n    type value = bool\n    our n.decode = n == 0\n"
def natImpl := "impl Decode(int, value = int):\n    our n.decode = n\n"
def second := "impl Decode(bool, value = int):\n    our b.decode = if b: 23 else: 91\n"
def acts := "act ask:\n    our choose: bool -> int\n    our decode(x: [ask] _) = catch x:\n        choose b, _ -> 42\n    our run(x: [ask] _) = catch x:\n        choose b, k -> k(0)\n    our finish(x: [ask] _) = catch x:\n        choose b, _ -> false\n"

def requiring := "role Decode 'a:\n    where 'a: Base\n    type value\n    our a.decode: value\n"
def base := "role Base 'a:\n    type value\n    our a.identity: value\n"
def baseImpl := "impl Base int:\n    type value = int\n    our n.identity = n\n"

def withBase (ids : List Nat) : Catalog 0 :=
  {catalog [0] with visible := fun r a =>
    if r == 0 then (catalog [0]).visible r a else if r == 1 && a == 0 then ids else []}

def callSteps : List (Step 0) := [.dot (visible 0),.dot (visible 1),.dot (visible 2)]

def leaf (w : Tail.Roles 0) (fuel : Nat) (t := request true)
    (ks := callSteps) : Tail.Package 0 where
  names := [0]
  decl _ := ⟨0,.producer 0 (.leaf 1 t)⟩
  steps _ := ks
  roles := w
  fuel := fuel

def mutualCalls : IO Unit := do
  let src := "my left n = if n == 0: request true else: right (n - 1)\n" ++
    "my right n = if n == 0: ({ask::choose true; ask::choose true}) else: left (n - 1)\n" ++
    "my request b = ask::choose b\n"
  let decl := acts ++ requiring ++ base ++ bitImpl
  for i in [0,1,2,5] do
    let call := "(left " ++ toString i ++ ").decode.run.finish"
    for fuel in [1,15,80] do
      let p := loop true i choose callSteps fuel
      compareProgram (decl ++ baseImpl ++ src ++ call)
        {p with roles := ⟨withBase [1],[(0,1)]⟩} fuel
      compareProgram (acts ++ role ++ bitImpl ++ second ++ src ++ call ++ ".decode")
        {p with roles := ⟨catalog [0],[]⟩,steps := fun _ => callSteps ++ [.dot (visible 0)]} fuel
    let p := loop true i choose callSteps 80
    compareProgram (decl ++ src ++ call) {p with roles := ⟨withBase [],[(0,1)]⟩} 80
      (some (Json.mkObj [("Unknown",.str "Base")]))
    compareProgram (decl ++ baseImpl ++ baseImpl ++ src ++ call)
      {p with roles := ⟨withBase [1,3],[(0,1)]⟩} 80 (some (Json.mkObj [("Ambiguous",.str "Base")]))

def compare : IO Unit := do
  mutualCalls
  let src := "(ask::choose true).decode.run.finish"
  let cycle := base.replace "    type value" "    where 'a: Decode\n    type value"
  let indirect := base.replace "    type value" "    where 'a: Seed\n    type value"
  let seed := "role Seed 'a:\n    type value\n    our a.original: value\n"
  for (decl,edges) in [(requiring ++ base,[(0,1)]), (cycle ++ requiring,[(0,1),(1,0)]),
      (role ++ cycle,[(1,0)])] do
    let ids := if edges == [(1,0)] then [] else [1]
    let impl := if ids.isEmpty then "" else baseImpl
    for fuel in [1,10,21,128] do
      compareProgram (decl ++ bitImpl ++ impl ++ acts ++ src) (leaf ⟨withBase ids,edges⟩ fuel) fuel
  for (decl,edges,ids,cause,label) in [(base,[(0,1)],[],"Unknown","Base"),
      (base ++ baseImpl ++ baseImpl,[(0,1)],[1,3],"Ambiguous","Base"),
      (indirect ++ baseImpl ++ seed,[(0,1),(1,2)],[1],"Unknown","Seed")] do
    compareProgram (requiring ++ bitImpl ++ decl ++ acts ++ src)
      (leaf ⟨withBase ids,edges⟩ 128) 128 (some (Json.mkObj [(cause,.str label)]))
  let positives := [(role ++ bitImpl,[0]), (natImpl ++ role,[1])]
  for fuel in [1,10,21,128] do
    for (decl,ids) in positives do
      let a := Tail.action fuel ⟨catalog ids,[]⟩ (request true) callSteps
      compareProgram (decl ++ acts ++ src) (leaf ⟨catalog ids,[]⟩ fuel) fuel
      sample (acts ++ decl ++ "my f n = if n == 0: (" ++ src ++ ") else: f (n - 1)\nf 2")
        (fun | 0 => ⟨0,.call 1 1 (.lit 2 (.num 2))⟩
             | _ => parity 3 1 (.action 10 a)) [0,1] fuel
    for i in [0,1] do
      compareProgram (second ++ role ++ bitImpl ++ "(" ++ toString i ++ ").decode.decode")
        (leaf ⟨catalog [0],[]⟩ fuel (.lit (.int i)) [.dot (visible 0),.dot (visible 0)]) fuel
  for (decl,ids,cause) in [("",[],"Unknown"),(bitImpl ++ natImpl,[0,1],"Ambiguous"),
      (natImpl ++ bitImpl,[1,0],"Ambiguous")] do
    compareProgram (role ++ decl ++ acts ++ src) (leaf ⟨catalog ids,[]⟩ 128) 128
      (some (Json.mkObj [(cause,.str "decode")]))

end Roles

def searchSource (reply test : String) :=
  "act ask:\n    our choose: bool -> int\n    our search(x: [ask] _) = catch x:\n" ++
    "        choose b, k -> " ++ reply ++ "\n    our finish(x: [ask] _) = catch x:\n" ++
    "        choose b, _ -> false\nmy test n = " ++ test ++ "\n(test 0).search.finish"

def withReply (body : Reply 0) (term : Term 0) (fuel : Nat) : Tail.Package 0 :=
  let search : Body 0 := ⟨.only [0],.cons choose none (body.lower id) none .nil,.nil⟩
  let final : Body 0 := ⟨.only [0],.cons choose none (.lit (.bit false)) none .nil,.nil⟩
  let lookup : Scope 0 := {scope 0 with bodies := fun i => [search,final][i]?}
  ⟨[0,1],(fun | 0 => ⟨0,.scalar (.call 1 1 (.lit 2 (.num 0)))⟩
              | _ => ⟨3,.producer 1 (.leaf 4 term)⟩),
    fun _ => [.dot lookup,.dot {lookup with name := 1}],fuel,fun _ => .zero,{}⟩

def multishot : IO Unit := do
  let bit := fun b => Reply.lit (n := 0) (.bit b)
  let force := fun e => Reply.test e (bit true) (bit false)
  let neg := fun e => Reply.test e (bit false) (bit true)
  let both := fun a b => Reply.test a (force b) (bit false)
  let either := fun a b => Reply.test a (bit true) (force b)
  let l := Reply.resume (n := 0) 0
  let r := Reply.resume (n := 0) 1
  let term := Term.casesOf (.isZero (request true)) (Reply.arms (.lit (.bit false)) (.lit (.bit true)))
  let test := "if (ask::choose true) == 0: false else: true"
  let examples := [
    ("if k(0): true else: k(1)",Reply.test l (bit true) r),
    ("{my x = k(0); if x: true else: k(1)}",Reply.bind l (.test (.var 0) (bit true) r)),
    ("if k(0): false else: b",Reply.test l (bit false) (.var 0)),
    ("k(0) or k(1)",either l r), ("k(0) and k(1)",both l r),
    ("not (k(0) or k(1))",neg (either l r)), ("not k(0) and not k(1)",both (neg l) (neg r)),
    ("not (k(0) and k(1))",neg (both l r)), ("not k(0) or not k(1)",either (neg l) (neg r))]
  for fuel in [1,15,31,128] do
    for (body,e) in examples do
      compareProgram (searchSource body test) (withReply e term fuel) fuel
    for (body,e) in [("k(k(3))",Reply.apply (.resume 3)),
        ("{my v = k(3); k(v)}",Reply.bind (.resume 3) (.apply (.var 0))),
        ("{k(3); k(7)}",Reply.bind (.resume 3) (.resume 7))] do
      compareProgram (searchSource body "ask::choose true") (withReply e (request true) fuel) fuel

def callers : IO Unit := do
  let src := fun b op => definitions ++
    "my left n = if n == 0: request " ++ toString (b : Bool) ++ " else: right (n - 1)\n" ++
    "my right n = if n == 0: ({" ++ op ++ "::choose true; ask::choose true}) else: left (n - 1)\n" ++
    "my request b = ask::choose b\n"
  for b in [true,false] do
    let prefixSrc := src b "ask"
    continuations prefixSrc b
    for n in [0,1,2,6] do
      for fuel in [1,80] do
        compareProgram (prefixSrc ++ "(left " ++ toString n ++ ").run.finish")
          (loop b n choose sequence fuel) fuel
    compareProgram (prefixSrc ++ "ask::finish(ask::run(left 2))")
      (loop b 2 choose [.explicit first,.explicit finish] 80) 80
    compareProgram (prefixSrc ++ "(left 0).run") (loop b 0 choose [.dot (scope 0)] 80) 80
      (some (Json.mkObj [("Unhandled",toJson [0,0])]))
    compareProgram (src b "other" ++ "(left 0).finish")
      (loop b 0 ⟨1,0⟩ [.dot (scope 1)] 80) 80 (some (Json.mkObj [("Ambiguous",.str "finish")]))
    compareProgram (definitions ++
      "my f b = (ask::choose b).run\n(f " ++ toString b ++ ").finish")
      ⟨[0,1],(fun | 0 => ⟨0,.scalar (.call 1 1 (.lit 2 (.bit b)))⟩
                  | _ => ⟨3,.producer 1 (payload 3 first.wrap)⟩),fun _ => [.dot (scope 1)],80,fun _ => .zero,{}⟩ 80
  -- A handled recursive call decides between a normal string result
  -- and an unrecoverable abort. Both programs have inferred type str.
  for n in [1,2] do
    let program := loop true n choose sequence 80
    let body := Expr.bind 24 (.call 1 1 (.lit 2 (.num n)))
      (.branch 25 (.binary 26 .eq (.read 24) (.lit 27 (.num 7)))
        (.lit 28 (.text "ok")) (.abort 29 (.lit 30 (.text "second request"))))
    let main := src true "ask" ++ "my reply = (left " ++ toString n ++
      ").run.finish\nif reply == 7: \"ok\" else: builtin::abort \"second request\""
    let test := {program with decl := fun i => if i = 0 then ⟨0,.scalar body⟩ else program.decl i}
    let some e := test.compile.entry 0 .bool | throw (IO.userError main)
    if e.returns != [.str] then throw (IO.userError main)
    compareProgram main test 80
  -- Two consumers of the same declaration. Equal chains share a body.
  for same in [true,false] do
    let second := if same then 1 else 2
    let expr := Expr.binary 1 .add (.call 2 1 (.lit 3 (.bit true)))
      (.call 4 second (.lit 5 (.bit false)))
    let names := if same then [0,1] else [0,1,2]
    let code := "my f b = ask::choose b\n((f true).run.finish) + ((f false)" ++
      (if same then ".run.finish)" else ".finish)")
    compareProgram (definitions ++ code)
      ⟨names,(fun | 0 => ⟨0,.scalar expr⟩
                  | 1 => ⟨6,.producer 1 (payload 6)⟩
                  | _ => ⟨10,.producer 2 (payload 10)⟩),
        (fun r => if r = 1 then sequence else [.dot (scope 1)]),80,fun _ => .zero,{}⟩ 80

end Methods

namespace EnumCalls

def make (tag : Nat) (e : Expr) : Cases.Input := .make ⟨0,tag⟩ (some e)

def call (layout : List (Option Nat)) (arity : Nat) (input : Cases.Input)
    (a b : Expr) (src : String) : IO Unit := do
  let site : Cases.Site := ⟨⟨0,arity,layout⟩,[⟨⟨0,0⟩,1⟩,⟨⟨0,1⟩,2⟩],input,40,44⟩
  let some c := site.validate | throw (IO.userError src)
  compareProgram src {
    names := [0,1,2]
    decl := fun
      | 0 => ⟨0,.dispatch c⟩
      | 1 => ⟨10,.scalar a⟩
      | _ => ⟨20,.scalar b⟩
    steps := fun _ => []
    fuel := 80 } 80

def compare : IO Unit := do
  let int := Expr.binary 11 .add (.read 10) (.lit 12 (.num 1))
  for flag in [true,false] do
    let test := Expr.lit 1 (.bit flag)
    for (s,v) in [("3",Value.num 3),("false",.bit false),("\"s\"",.text "s")] do
      let value := Expr.lit 2 v
      let arg := Cases.Input.branch test (make 1 value) (.make ⟨0,0⟩ none)
      for (text,exit) in [("0",Expr.lit 11 (.num 0)),("builtin::abort \"nil\"",.abort 11 (.lit 12 (.text "nil")))] do
        call [none,some 0] 1 arg exit (.read 20)
          ("my get v = case v: nil -> " ++ text ++ ", just x -> x\nget (if " ++
            toString flag ++ ": just " ++ s ++ " else: nil)")
      let both := Cases.Input.branch test (make 1 value) (make 0 (.lit 3 (.num 3)))
      for shared in [true,false] do
        let decl := if shared then "enum pair 'a = l 'a | r 'a" else "enum pair 'a 'b = l 'a | r 'b"
        call [some 0,some (if shared then 0 else 1)] (if shared then 1 else 2)
          both int (.read 20)
          (decl ++ "\nmy get v = case v: pair::l x -> x + 1, pair::r x -> x\n" ++
            "get (if " ++ toString flag ++ ": pair::r " ++ s ++ " else: pair::l 3)")
      call [some 0,some 1] 2 both int (.read 20)
        ("my get v = case v: ok x -> x + 1, err y -> y\nget (if " ++
          toString flag ++ ": err " ++ s ++ " else: ok 3)")
    let payload := Expr.action 3 (Action.prepare 80 (Methods.chain (Methods.request flag)))
    call [none,some 0] 1 (make 1 payload)
      (.abort 11 (.lit 12 (.text "nil"))) (.read 20)
      (Methods.definitions ++ "my get v = case v: nil -> builtin::abort \"nil\", just x -> x\n" ++
        "get (just ((ask::choose " ++ toString flag ++ ").run.finish))")
  -- The unchosen, non-forwarding arm still contributes an int. It is
  -- checked at never when no value of that parameter is constructed.
  call [some 0,some 1] 2 (make 1 (.lit 1 (.text "x"))) int (.read 20)
    "my get v = case v: ok x -> x + 1, err y -> y\nget (err \"x\")"
  for n in [0,1,3,8] do
    let arg := make 1 (.call 1 1 (.lit 2 (.num n)))
    let site : Cases.Site := ⟨⟨0,1,[none,some 0]⟩,[⟨⟨0,0⟩,2⟩,⟨⟨0,1⟩,3⟩],arg,40,42⟩
    let some c := site.validate | throw (IO.userError "opt")
    let src := "my rec n = if n == 0: \"done\" else: rec (n - 1)\n" ++
      "my get v = case v: nil -> false, just x -> x\nget (just (rec " ++ toString n ++ "))"
    let d := parity 4 1 (.lit 11 (.text "done"))
    compareProgram src {
      names := [0,1,2,3]
      decl := fun
        | 0 => ⟨0,.dispatch c⟩
        | 1 => ⟨d.param,.scalar d.body⟩
        | 2 => ⟨12,.scalar (.lit 13 (.bit false))⟩
        | _ => ⟨14,.scalar (.read 14)⟩
      steps := fun _ => []
      fuel := 80 } 80

def recursive : IO Unit := do
  let sub := Expr.binary 11 .sub (.read 10) (.lit 12 (.num 1))
  let test := Expr.binary 13 .eq (.read 10) (.lit 14 (.num 0))
  let argument := Cases.Input.branch test (.make ⟨0,0⟩ none) (make 1 sub)
  let opt (i x) : Cases.Site :=
    ⟨⟨0,1,[none,some 0]⟩,[⟨⟨0,0⟩,1⟩,⟨⟨0,1⟩,2⟩],x,i,i+2⟩
  let some step := (opt 15 argument).validate | throw (IO.userError "recursive step")
  for n in [0,1,2,3,5,8] do
    let some entry := (opt 18 (make 1 (.lit 1 (.num n)))).validate | throw (IO.userError "recursive start")
    let src := "my again m = case m: nil -> 0, just x -> step x\n" ++
      "my step x = again (if x == 0: nil else: just (x - 1))\nagain (just " ++ toString n ++ ")"
    compareProgram src {
      names := [0,1,2,3]
      decl := fun
        | 0 => ⟨0,.dispatch entry⟩
        | 1 => ⟨2,.scalar (.lit 3 (.num 0))⟩
        | 2 => ⟨4,.scalar (.call 5 3 (.read 4))⟩
        | _ => ⟨10,.dispatch step⟩
      steps := fun _ => []
      fuel := 80 } 80

def nested : IO Unit := do
  let top : Cases.Site := ⟨⟨0,1,[none,some 0]⟩,
    [⟨⟨0,1⟩,1⟩,⟨⟨0,0⟩,2⟩],make 1 (.lit 1 (.num 3)),12,14⟩
  let inner : Cases.Site := ⟨⟨1,2,[some 0,some 1]⟩,
    [⟨⟨1,0⟩,3⟩,⟨⟨1,1⟩,4⟩],.make ⟨1,0⟩ (some (.read 2)),15,17⟩
  let some a := top.validate | throw (IO.userError "opt")
  let some b := inner.validate | throw (IO.userError "result")
  compareProgram "case just 3: just x -> (case ok x: ok y -> y, err _ -> false), nil -> 0" {
    names := [0,1,2,3,4]
    decl := fun
      | 0 => ⟨0,.dispatch a⟩
      | 1 => ⟨2,.dispatch b⟩
      | 2 => ⟨3,.scalar (.lit 4 (.num 0))⟩
      | 3 => ⟨5,.scalar (.read 5)⟩
      | _ => ⟨6,.scalar (.lit 7 (.bit false))⟩
    steps := fun _ => []
    fuel := 80 } 80
  let duplicate := {top with
    input := .make ⟨0,0⟩ none
    rows := [⟨⟨0,0⟩,1⟩,⟨⟨0,0⟩,2⟩,⟨⟨0,1⟩,3⟩]}
  let some c := duplicate.validate | throw (IO.userError "shadowed")
  compareProgram "case nil: nil -> 7, nil -> false, just x -> x" {
    names := [0,1,2,3]
    decl := fun
      | 0 => ⟨0,.dispatch c⟩
      | 1 => ⟨1,.scalar (.lit 2 (.num 7))⟩
      | 2 => ⟨3,.scalar (.lit 4 (.bit false))⟩
      | _ => ⟨5,.scalar (.read 5)⟩
    steps := fun _ => []
    fuel := 80 } 80

def caller : IO Unit := do
  for b in [true,false] do
    let top : Cases.Site := ⟨⟨0,1,[none,some 0]⟩,
      [⟨⟨0,0⟩,2⟩,⟨⟨0,1⟩,3⟩],make 1 (.call 1 1 (.lit 2 (.bit b))),13,15⟩
    let some c := top.validate | throw (IO.userError "handled")
    let src := Methods.definitions ++ "my fire b = ask::choose b\n" ++
      "my get v = case v: nil -> 0, just n -> n + ((fire false).run.finish)\n" ++
      "get (just ((fire " ++ toString b ++ ").run.finish))"
    for fuel in [1,80] do
      compareProgram src {
        names := [0,1,2,3]
        decl := fun
          | 0 => ⟨0,.dispatch c⟩
          | 1 => ⟨3,.producer 1 (Methods.payload 3)⟩
          | 2 => ⟨7,.scalar (.lit 8 (.num 0))⟩
          | _ => ⟨9,.scalar (.binary 10 .add (.read 9) (.call 11 1 (.lit 12 (.bit false))))⟩
        steps := fun _ => Methods.sequence
        fuel := fuel } fuel

end EnumCalls

namespace ReturnCalls

def catalog : Returns.Catalog
  | 0 => ⟨1,#[0,1]⟩
  | _ => ⟨2,#[1,2]⟩

def render (ts : List Base) : String :=
  if ts.isEmpty then "never" else String.intercalate " | " ((canonical ts).map label)

def title (e : Returns.Entry) : String :=
  match e.kind with
  | .scalar => render (e.outputs.headD (0,[])).2
  | .named o =>
    let args := e.outputs.tail.map fun (_,ts) =>
      if (canonical ts).length > 1 then "(" ++ render ts ++ ")" else render ts
    String.intercalate " " ((if o = 0 then "opt" else "result")::args)

def observation : Returns.Result → Json
  | .ok (.scalar v) => outcome (.ok v)
  | .ok (.tagged o k v) =>
    let name := if o = 0 then (if k = 0 then "opt::nil" else "opt::just")
                else if k = 0 then "result::ok" else "result::err"
    let value := if o = 0 && k = 0 then Json.null else outcome (.ok v)
    Json.mkObj [("Tagged",.arr #[.str name,value])]
  | .abort msg => outcome (.abort msg)
  | .timeout => outcome .timeout
  | .stuck => outcome .stuck

/-- Traverse emitted chunks in instruction order. A private target
    is a direct cell read in the serialized Rust body. -/
def scalarTargets : Code → List Nat
  | .call i k => i :: scalarTargets k
  | .save _ b k => scalarTargets b ++ scalarTargets k
  | .test a b k => scalarTargets a ++ scalarTargets b ++ scalarTargets k
  | .ret | .stop => []
  | .push _ k | .action _ k | .load _ k | .op _ k | .index _ k | .cast _ k | .display k => scalarTargets k

def targets : Returns.Block → List Nat
  | .read _ => []
  | .scalar e | .make _ _ e | .abort e => scalarTargets e
  | .bind _ a b => targets a ++ targets b
  | .jump i e => scalarTargets e ++ [i]
  | .cases _ _ a => targets a
  | .branch e a b => scalarTargets e ++ targets a ++ targets b

def blockActions (i : Nat) : Returns.Block → List (Nat × Json) → List (Nat × Json)
  | .read _,t => t
  | .scalar e,t | .make _ _ e,t | .jump _ e,t | .abort e,t => actions i e t
  | .bind _ a b,t => blockActions i a (blockActions i b t)
  | .cases _ _ a,t => blockActions i a t
  | .branch c a b,t => actions i c (blockActions i a (blockActions i b t))

/-- Exercise every address, including private initializers and argument
    types with no entry. The externally callable entries must agree with
    both the full image and the source after the same initialization. -/
def callsAfterStartup (src : String) (p : Returns.Program 0) (c : Tail.Choices 0)
    (jobs : List Nat) (table : Returns.Table) : IO (Array Json) := do
  let some file := p.compile | throw (IO.userError src)
  let full := Returns.load file
  let mut trials := #[]
  for i in p.names do
    for arg in [Value.num 2,.bit true,.text "x",.rat (Rat.ofInt 2),
        .float (Number.toFloat (Rat.ofInt 2))] do
      let key := Specialize.key i arg.kind
      let entry := table.read key
      let keep := !jobs.contains i || arg.kind == .bool
      if entry.isSome != (keep && (full.read key).isSome) then throw (IO.userError src)
      for depth in [0,1,3,8] do
        let mut expected := Json.null
        if entry.isSome && !jobs.contains i then
          let v := Returns.Cells.startup (fun h => p.reference c jobs h depth) i arg .empty jobs
          if v == .stuck ||
              v != Returns.Cells.startup (Returns.Cells.loaded table depth) i arg .empty jobs ||
              v != Returns.Cells.startup (Returns.Cells.loaded full depth) i arg .empty jobs then
            throw (IO.userError src)
          expected := observation v
        trials := trials.push (Json.arr #[toJson i,outcome (.ok arg),toJson depth,expected])
  return trials

def programSample (src : String) (first count : Nat) (p : Returns.Program 0)
    (incomplete : String := "x") : IO Unit := do
  let jobs := List.range' first count
  let some c := p.resolve | throw (IO.userError src)
  let m := p.lower c
  let mut ty := none
  let mut samples := #[]
  let mut signatures := #[]
  let mut handlers : Array (Nat × Json) := #[]
  let mut slots : Array (Nat × Json) := #[]
  let mut calls := #[]
  let compile (q : Returns.Program 0) :=
    if jobs.isEmpty then q.compile else q.boot jobs
  let alternative := compile {p with names := p.names.reverse}
  let file := compile p
  if file.isSome != alternative.isSome then throw (IO.userError src)
  let mut rejection := none
  if let some image := file then
    let table := Returns.load image
    calls ← callsAfterStartup src p c jobs table
    let other := Returns.load (alternative.getD [])
    let some main := table.read (Specialize.key 0 .bool) | throw (IO.userError src)
    ty := some (title main)
    let mut last := none
    for (pc,e) in image do
      let some same := other.read pc | throw (IO.userError src)
      if same.kind != e.kind || same.outputs != e.outputs then throw (IO.userError src)
      let owner := match e.kind with | .scalar => none | .named o => some o
      signatures := signatures.push (Json.arr #[toJson pc,toJson owner,
        toJson (e.outputs.map fun p => render p.2)])
      let i := pc / 6
      if last != some i then
        handlers := handlers ++ (blockActions i e.body []).toArray
        for j in targets e.body do
          if j ≥ first then
            slots := slots.push (i,Json.mkObj [("Capture",toJson (j-first))])
      last := some i
    let depths := if jobs.isEmpty then [0,1,2,3,5,9,24] else [0,1,2,3,4,5,6,9,24]
    for n in depths do
      let v := Returns.Cells.startup (fun h => p.reference c jobs h n) 0 (.bit false) .empty jobs
      if v != Returns.Cells.startup (Returns.Cells.original m jobs n) 0 (.bit false) .empty jobs then
        throw (IO.userError src)
      let x := Returns.Cells.startup (Returns.Cells.loaded table n) 0 (.bit false) .empty jobs
      if v == .stuck || v != x then throw (IO.userError src)
      if jobs.isEmpty && (v != m.run n 0 (.bit false) || v != Returns.drive table n 0 (.bit false))
        then throw (IO.userError src)
      samples := samples.push (toJson (n,observation v))
  else if let some s := m.discover then
    if !Capture.check (m.lower s) jobs then
      rejection := some (Json.mkObj [("BeforeInitialization",.str incomplete)])
  IO.println (Json.mkObj [("source",.str src),("ty",toJson ty),("samples",.arr samples),
    ("entries",.arr #[]),("projections",.arr signatures),("handlers",toJson handlers),
    ("calls",.arr calls),
    ("rejection",toJson rejection),("captures",toJson (count,slots)),("fuel",toJson 65536)]).compress

def emitSample (src : String) (first count : Nat) (d : Nat → Returns.Heads.Function)
    (incomplete : String := "x") : IO Unit := do
  let m : Returns.Heads.Source := ⟨List.range (first + count),d,catalog,{}⟩
  programSample src first count m.asProgram incomplete

def sample (src : String) (size : Nat) (d : Nat → Returns.Heads.Function) : IO Unit :=
  emitSample src size 0 d

def numericSamples : IO Unit := do
  let half := Expr.binary 1 .div (.lit 2 (.num 1)) (.lit 3 (.num 2))
  let value := Expr.lit 4 (.float (Number.toFloat (Rat.ofInt 2)))
  for (src,e) in [
      ("1 / 2",half),
      ("2.0",value),
      ("(1 / 2) * 2",.binary 5 (.rational .mul) half (.lit 6 (.num 2))),
      ("2.0 + (1 / 2)",.binary 5 (.real .add) value half),
      ("(1 / 2) / 0",.binary 5 (.rational .div) half (.lit 6 (.num 0))),
      ("1 / 0",.binary 5 .div (.lit 6 (.num 1)) (.lit 7 (.num 0))),
      ("2.0 / 0",.binary 5 (.real .div) value (.lit 6 (.num 0))),
      ("if true: 1 else: 2.0",.branch 5 (.lit 6 (.bit true)) (.lit 7 (.num 1)) value)] do
    sample src 1 fun _ => ⟨0,.scalar e⟩
  for (ty,k) in [("rat",Base.rat),("frac",.rat),("float",.float)] do
    sample ("my v: " ++ ty ++ " = 1\nv") 1 fun _ =>
      ⟨0,.bind (.scalar (.ascribe 2 [k] (.lit 3 (.num 1)))) (.scalar (.read 2))⟩

def compare : IO Unit := do
  numericSamples
  for n in [0,1,2,4,12] do
    let pick : Returns.Heads.Function := ⟨1,.branch 2
      (.binary 4 .eq (.read 1) (.lit 5 (.num 0))) (.make 6 0 0 none)
      (.branch 8 (.binary 10 .eq (.read 1) (.lit 11 (.num 1)))
        (.make 12 0 1 (some (.read 1)))
        (.jump 14 1 (.binary 16 .sub (.read 1) (.lit 17 (.num 1)))))⟩
    let src := "my pick x = if x == 0: nil else: if x == 1: just x else: pick (x - 1)\n"
    let call := Returns.Heads.Raw.jump 21 1 (.lit 20 (.num n))
    sample (src ++ "pick " ++ toString n) 2 fun
      | 0 => ⟨0,call⟩
      | _ => pick
    sample (src ++ "my get v = case v: nil -> 0, just x -> x\nmy a = pick " ++
        toString n ++ "\n(get a) + (get a)") 4 fun
      | 0 => ⟨0,.bind call
          (.bind (.cases 23 0 #[2,3] (.read 21))
          (.bind (.cases 24 0 #[2,3] (.read 21))
            (.scalar (.binary 25 .add (.read 23) (.read 24)))))⟩
      | 1 => pick
      | 2 => ⟨26,.scalar (.lit 27 (.num 0))⟩
      | _ => ⟨28,.scalar (.read 28)⟩
  for b in [true,false] do
    for (s,v) in [("1",Value.num 1),("false",.bit false),("\"s\"",.text "s")] do
      let src := "my wrap x = if " ++ toString b ++ ": ok x else: err \"bad\"\n"
      let wrap : Returns.Heads.Function := ⟨1,.branch 2 (.lit 5 (.bit b))
        (.make 6 1 0 (some (.read 1))) (.make 9 1 1 (some (.lit 12 (.text "bad"))))⟩
      let input := Returns.Heads.Raw.jump 13 1 (.lit 16 v)
      sample (src ++ "wrap " ++ s) 2 fun
        | 0 => ⟨0,input⟩
        | _ => wrap
      sample (src ++ "case wrap " ++ s ++ ": ok x -> x + 1, err e -> e") 4 fun
        | 0 => ⟨0,.cases 17 1 #[2,3] input⟩
        | 1 => wrap
        | 2 => ⟨18,.scalar (.binary 19 .add (.read 18) (.lit 20 (.num 1)))⟩
        | _ => ⟨21,.scalar (.read 21)⟩
    sample ("my f b = if b: just \"yes\" else: builtin::abort \"stop\"\nf " ++ toString b) 2 fun
      | 0 => ⟨0,.jump 1 1 (.lit 3 (.bit b))⟩
      | _ => ⟨4,.branch 5 (.read 4) (.make 7 0 1 (some (.lit 9 (.text "yes"))))
            (.abort 10 (.lit 12 (.text "stop")))⟩
    -- A nonreturning arm must not force a scalar result on the other arm.
    sample ("my make b = if b: just 8 else: nil\n" ++
        "my next x = case x: nil -> builtin::abort \"missing\", just y -> ok y\n" ++
        "next (make " ++ toString b ++ ")") 4 fun
      | 0 => ⟨0,.cases 1 0 #[2,3] (.jump 4 1 (.lit 6 (.bit b)))⟩
      | 1 => ⟨7,.branch 8 (.read 7) (.make 10 0 1 (some (.lit 12 (.num 8)))) (.make 13 0 0 none)⟩
      | 2 => ⟨15,.abort 16 (.lit 17 (.text "missing"))⟩
      | _ => ⟨18,.make 19 1 0 (some (.read 18))⟩
    -- The same bottom-returning definition works with two owners.
    sample ("my fail n = builtin::abort \"stop\"\n" ++
        "my first b = if b: just true else: fail 1\n" ++
        "my second b = if b: fail 2 else: ok 1\n" ++
        "my a = first true\nsecond " ++ toString b) 4 fun
      | 0 => ⟨0,.bind (.jump 1 2 (.lit 3 (.bit true))) (.jump 4 3 (.lit 7 (.bit b)))⟩
      | 1 => ⟨8,.abort 9 (.lit 10 (.text "stop"))⟩
      | 2 => ⟨11,.branch 12 (.read 11) (.make 14 0 1 (some (.lit 16 (.bit true))))
          (.jump 17 1 (.lit 18 (.num 1)))⟩
      | _ => ⟨19,.branch 20 (.read 19) (.jump 23 1 (.lit 24 (.num 2)))
          (.make 25 1 0 (some (.lit 28 (.num 1))))⟩
    -- No head comes from this cycle. The value branch fixes the join.
    sample ("my a n = b n\nmy b n = a n\nif " ++ toString b ++ ": a 1 else: just 4") 3 fun
      | 0 => ⟨0,.branch 1 (.lit 3 (.bit b)) (.jump 4 1 (.lit 5 (.num 1)))
          (.make 6 0 1 (some (.lit 8 (.num 4))))⟩
      | 1 => ⟨9,.jump 10 2 (.read 9)⟩
      | _ => ⟨11,.jump 12 1 (.read 11)⟩
  -- Both paths in a returning cycle must propagate to every member.
  for n in [0,3,8] do
    sample ("my a x = b x\nmy b x = if x == 0: just x else: a (x - 1)\na " ++
        toString n) 3 fun
      | 0 => ⟨0,.jump 1 1 (.lit 3 (.num n))⟩
      | 1 => ⟨4,.jump 5 2 (.read 4)⟩
      | _ => ⟨7,.branch 8 (.binary 10 .eq (.read 7) (.lit 11 (.num 0)))
          (.make 12 0 1 (some (.read 7))) (.jump 14 1 (.binary 16 .sub (.read 7) (.lit 17 (.num 1))))⟩
  sample ("my a x = if x: b x else: just 1\n" ++
      "my b y = if y: a y else: ok 2\na true") 3 fun
    | 0 => ⟨0,.jump 1 1 (.lit 4 (.bit true))⟩
    | 1 => ⟨5,.branch 6 (.read 5) (.jump 9 2 (.read 5))
        (.make 12 0 1 (some (.lit 14 (.num 1))))⟩
    | _ => ⟨15,.branch 16 (.read 15) (.jump 19 1 (.read 15))
        (.make 22 1 0 (some (.lit 25 (.num 2))))⟩
  sample "my spin x = spin x\ncase spin true: nil -> false, just x -> x" 4 fun
    | 0 => ⟨0,.cases 1 0 #[2,3] (.jump 4 1 (.lit 5 (.bit true)))⟩
    | 1 => ⟨6,.jump 7 1 (.read 6)⟩
    | 2 => ⟨8,.scalar (.lit 9 (.bit false))⟩
    | _ => ⟨10,.scalar (.read 10)⟩

open Methods.Roles (acts role bitImpl second base baseImpl requiring withBase callSteps visible) in
def methods : IO Unit := do
  for flag in [true,false] do
    let input := "(ask::choose " ++ toString flag ++ ").decode.run.finish"
    for more in [false,true] do
      let decl := acts ++ (if more then role ++ bitImpl ++ second else
        requiring ++ bitImpl ++ base ++ baseImpl)
      let w : Tail.Roles 0 := if more then ⟨Methods.Roles.catalog [0],[]⟩ else
        ⟨withBase [1],[(0,1)]⟩
      let ks := if more then callSteps ++ [.dot (visible 0)] else callSteps
      let value := input ++ (if more then ".decode" else "")
      let code := Tail.action 65536 w (Methods.request flag) ks
      let body := Returns.Heads.Raw.make 10 0 1 (some (.action 12 code))
      let src := decl ++ "my pick n = if n == 0: just (" ++ value ++ ") else: pick (n - 1)\n"
      for count in [0,2,4] do
        sample (src ++ "pick " ++ toString count) 2 fun
          | 0 => ⟨0,.jump 1 1 (.lit 3 (.num count))⟩
          | _ => ⟨4,.branch 5 (.binary 7 .eq (.read 4) (.lit 8 (.num 0))) body
            (.jump 13 1 (.binary 15 .sub (.read 4) (.lit 16 (.num 1))))⟩
      emitSample (decl ++ "my a = just (" ++ value ++ ")\nmy read y = a\nread false") 2 1 fun
        | 0 => ⟨0,.jump 1 1 (.lit 3 (.bit false))⟩
        | 1 => ⟨4,Returns.Cells.get 5 7 2⟩
        | _ => ⟨8,body⟩
      let fire := decl ++ "my fire n = if n == 0: ask::choose " ++ toString flag ++
        " else: fire (n - 1)\n"
      let producer : Returns.Decl 0 := ⟨4,.tail (.producer 1
        (.split 5 (.binary 6 .eq (.read 4) (.lit 7 (.num 0))) (.leaf 8 (Methods.request flag))
          (.jump 9 1 (.binary 10 .sub (.read 4) (.lit 11 (.num 1))))))⟩
      let wrap (arg : String) := "just ((fire " ++ arg ++ ").decode.run.finish" ++
        (if more then ".decode" else "") ++ ")"
      for count in [0,2,4] do
        let joint : Returns.Program 0 := {
          names := [0,1,2], catalog := catalog, steps := fun _ => ks, roles := w, fuel := 65536
          decl := fun
            | 0 => ⟨0,.value (.jump 1 2 (.lit 3 (.num count)))⟩
            | 1 => producer
            | _ => ⟨12,.value (.make 13 0 1 (some (.call 15 1 (.read 12))))⟩ }
        programSample (fire ++ "my wrap n = " ++ wrap "n" ++ "\nwrap " ++ toString count) 3 0 joint
      let init : Returns.Program 0 := {
        names := [0,1,2,3], catalog := catalog, steps := fun _ => ks, roles := w, fuel := 65536
        decl := fun
          | 0 => ⟨0,.value (.jump 1 2 (.lit 3 (.bit false)))⟩
          | 1 => producer
          | 2 => ⟨12,.value (Returns.Cells.get 13 15 3)⟩
          | _ => ⟨16,.value (.make 17 0 1 (some (.call 19 1 (.lit 20 (.num 2)))))⟩ }
      programSample (fire ++ "my a = " ++ wrap "2" ++ "\nmy read y = a\nread false") 3 1 init

def captured : IO Unit := do
  for flag in [true,false] do
    for n in [0,1,3,9] do
      let recDefs := "my down n = if n == 0: get y else: down (n - 1)\n" ++
        "my get v = case v: nil -> 0, just x -> x + x\n"
      let values := "my a = if " ++ toString flag ++ ": just 21 else: nil\nmy y = a\n"
      for src in [recDefs ++ values,values ++ recDefs] do
        emitSample (src ++ "down " ++ toString n) 4 2 fun
          | 0 => ⟨0,.jump 1 1 (.lit 2 (.num n))⟩
          | 1 => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
            (.cases 7 0 #[2,3] (Returns.Cells.get 28 30 5))
            (.jump 8 1 (.binary 9 .sub (.read 3) (.lit 10 (.num 1))))⟩
          | 2 => ⟨11,.scalar (.lit 12 (.num 0))⟩
          | 3 => ⟨13,.scalar (.binary 14 .add (.read 13) (.read 13))⟩
          | 4 => ⟨15,.branch 16 (.lit 18 (.bit flag))
            (.make 19 0 1 (some (.lit 21 (.num 21)))) (.make 22 0 0 none)⟩
          | _ => ⟨24,Returns.Cells.get 25 27 4⟩
    for (txt,val) in [("7",Value.num 7),("false",.bit false),("\"s\"",.text "s")] do
      let src := "my pair = if " ++ toString flag ++ ": ok " ++ txt ++ " else: err \"bad\"\n" ++
        "my read b = pair\n"
      let pair : Returns.Heads.Function := ⟨25,.branch 10 (.lit 13 (.bit flag))
        (.make 14 1 0 (some (.lit 17 val))) (.make 18 1 1 (some (.lit 21 (.text "bad"))))⟩
      let read := Returns.Heads.Raw.jump 1 1 (.lit 4 (.bit false))
      emitSample (src ++ "read false") 2 1 fun
        | 0 => ⟨0,read⟩
        | 1 => ⟨5,Returns.Cells.get 6 9 2⟩
        | _ => pair
      emitSample (src ++ "case read false: ok x -> x, err e -> e") 4 1 fun
        | 0 => ⟨0,.cases 22 1 #[2,3] read⟩
        | 1 => ⟨5,Returns.Cells.get 6 9 4⟩
        | 2 => ⟨23,.scalar (.read 23)⟩
        | 3 => ⟨24,.scalar (.read 24)⟩
        | _ => pair
    let src := "my pair = if " ++ toString flag ++ ": just 4 else: just \"bad\"\n"
    let pair : Returns.Heads.Function := ⟨12,.branch 13 (.lit 15 (.bit flag))
      (.make 16 0 1 (some (.lit 18 (.num 4)))) (.make 19 0 1 (some (.lit 21 (.text "bad"))))⟩
    emitSample (src ++ "my read b = pair\nread true") 2 1 fun
      | 0 => ⟨0,.jump 1 1 (.lit 3 (.bit true))⟩
      | 1 => ⟨4,Returns.Cells.get 5 7 2⟩
      | _ => pair
    emitSample (src ++ "my f i = case pair: nil -> 0, just x -> x + x\nf true") 4 1 fun
      | 0 => ⟨0,.jump 1 1 (.lit 2 (.bit true))⟩
      | 1 => ⟨3,.cases 4 0 #[2,3] (Returns.Cells.get 5 7 4)⟩
      | 2 => ⟨8,.scalar (.lit 9 (.num 0))⟩
      | 3 => ⟨10,.scalar (.binary 11 .add (.read 10) (.read 10))⟩
      | _ => pair
    -- Even an unchosen arm reaches the binding under §2.1.
    for early in [false,true] do
      let definitions := if early then "my y = f 0\nmy x = 10 + 20\n" else
        "my x = 10 + 20\nmy y = f 0\n"
      let x := if early then 6 else 5
      let y := if early then 5 else 6
      emitSample ("my a = if " ++ toString flag ++ ": just 1 else: nil\n" ++
          "my f i = case a: nil -> x, just v -> v\n" ++ definitions ++ "y") 4 3 fun
        | 0 => ⟨0,Returns.Cells.get 1 2 y⟩
        | 1 => ⟨3,.cases 4 0 #[2,3] (Returns.Cells.get 5 7 4)⟩
        | 2 => ⟨8,Returns.Cells.get 9 10 x⟩
        | 3 => ⟨11,.scalar (.read 11)⟩
        | 4 => ⟨12,.branch 13 (.lit 15 (.bit flag)) (.make 16 0 1 (some (.lit 18 (.num 1))))
            (.make 19 0 0 none)⟩
        | i => if i = x then ⟨21,.scalar (.binary 22 .add (.lit 23 (.num 10)) (.lit 24 (.num 20)))⟩
               else ⟨25,.jump 26 1 (.lit 27 (.num 0))⟩
    -- The unused second initializer can abort before the first public call.
    emitSample ("my x = if " ++ toString flag ++ ": builtin::abort \"first\" else: just 7\n" ++
        "my y = builtin::abort \"last\"\nmy f i = x\nf 1") 2 2 fun
      | 0 => ⟨0,.jump 1 1 (.lit 3 (.num 1))⟩
      | 1 => ⟨4,Returns.Cells.get 5 7 2⟩
      | 2 => ⟨8,.branch 9 (.lit 11 (.bit flag)) (.abort 12 (.lit 13 (.text "first")))
          (.make 14 0 1 (some (.lit 16 (.num 7))))⟩
      | _ => ⟨17,.abort 18 (.lit 19 (.text "last"))⟩

end ReturnCalls

/-- Both normal and aborting reads pass through saved scalar and
    tagged images, including calls receiving the whole element union. -/
def indexed : IO Unit := do
  let keys : List (String × Expr) :=
    [("-1",.lit 7 (.num (-1))),("0",.lit 7 (.num 0)),("1",.lit 7 (.num 1)),
     ("2",.lit 7 (.num 2)),("9999999999999999999999",.lit 7 (.num 9999999999999999999999)),
     ("true",.lit 7 (.bit true)),("builtin::abort \"key\"",.abort 7 (.lit 8 (.text "key")))]
  for (a,x) in [("1",Expr.lit 1 (.num 1)),("true",.lit 1 (.bit true)),
      ("\"abc\"",.lit 1 (.text "abc")),("builtin::abort \"first\"",.abort 1 (.lit 9 (.text "first")))] do
    for (b,y) in [("2",Expr.lit 2 (.num 2)),("\"x\"",.lit 2 (.text "x")),
        ("builtin::abort \"second\"",.abort 2 (.lit 10 (.text "second")))] do
      for (i,k) in keys do
        let src := "my id x = x\nmy xs = [" ++ a ++ ", " ++ b ++ "]\nmy ys = xs\nid ys[" ++ i ++ "]"
        let body := ListSpan.allocate 3 (.call 6 1 (.index 5 ⟨3,2⟩ k)) [x,y]
        sample src (fun | 0 => ⟨0,body⟩ | _ => ⟨11,.read 11⟩) [0,1]
  for (i,k) in keys do
    sample ("[][" ++ i ++ "]") (fun _ => ⟨0,.index 1 ⟨1,0⟩ k⟩) [0]
    sample ("my pick i = [1, \"abc\"][i]\npick (" ++ i ++ ")") (fun
      | 0 => ⟨0,.call 1 1 k⟩
      | _ => ⟨2,ListSpan.allocate 3 (.index 5 ⟨3,2⟩ (.read 2))
          [.lit 11 (.num 1),.lit 12 (.text "abc")]⟩) [0,1]
    sample ("my f x = [1, x, x]\nmy a = f true\na[" ++ i ++ "]")
      (fun _ => ⟨0,.bind 2 (.lit 1 (.bit true)) (ListSpan.allocate 3 (.index 6 ⟨3,3⟩ k)
        [.lit 11 (.num 1),.read 2,.read 2])⟩) [0]
  let get (x : Nat) (j : Int) := Expr.index x ⟨3,2⟩ (.lit (x+1) (.num j))
  for (t,v) in [("2",Value.num 2),("false",.bit false)] do
    sample ("my xs = [1, " ++ t ++ "]\nmy ys = xs\nxs[0] + ys[1]")
      (fun _ => ⟨0,ListSpan.allocate 3 (.binary 5 .add (get 6 0) (get 8 1))
        [.lit 1 (.num 1),.lit 2 v]⟩) [0]
  for flag in [true,false] do
    sample ("my xs = [1, 2]\nif " ++ toString flag ++ ": xs[0] else: xs[-1]")
      (fun _ => ⟨0,ListSpan.allocate 3 (.branch 5 (.lit 10 (.bit flag)) (get 6 0) (get 8 (-1)))
        [.lit 1 (.num 1),.lit 2 (.num 2)]⟩) [0]
  sample "my down n = if n == 0: 1 else: down (n - 1)\nmy xs = [8, down 3]\nxs[down 2]"
    (fun | 0 => ⟨0,ListSpan.allocate 3 (.index 5 ⟨3,2⟩ (.call 6 1 (.lit 7 (.num 2))))
        [.lit 1 (.num 8),.call 2 1 (.lit 8 (.num 3))]⟩
         | _ => parity 12 1 (.lit 20 (.num 1))) [0,1]

/-- Include late demands that change a prior read's public type, even
    when the computation aborts or the index is invalid. -/
def annotations : IO Unit := do
  let values := [("1",Expr.lit 1 (.num 1)),("true",.lit 1 (.bit true)),
    ("\"y\"",.lit 1 (.text "y")),("builtin::abort \"x\"",.abort 1 (.lit 2 (.text "x")))]
  let key := Expr.lit 9 (.num 0)
  let calls (body : Expr) : Defs
    | 0 => ⟨0,body⟩
    | _ => ⟨20,.read 20⟩
  for (name,ks) in [("int",[Base.int]),("str",[.str]),("bool",[.bool]),("never",[])] do
    for (src,e) in values do
      sample ("my v: " ++ name ++ " = " ++ src ++ "\nv")
        (fun _ => ⟨0,.bind 3 (.ascribe 3 ks e) (.read 3)⟩) [0]
      sample ("my narrow x = x as " ++ name ++ "\nnarrow (" ++ src ++ ")")
        (fun | 0 => ⟨0,.call 3 1 e⟩ | _ => ⟨10,.ascribe 11 ks (.read 10)⟩) [0,1]
      sample ("my xs = [" ++ src ++ "]\nxs[0] as " ++ name)
        (fun _ => ⟨0,ListSpan.allocate 3 (.ascribe 5 ks (.index 6 ⟨3,1⟩ key)) [e]⟩) [0]
      let fixed := "my ys: list " ++ name ++ " = zs\n"
      let start := "my id x = x\nmy xs = [" ++ src ++ "]\nmy zs = xs\n"
      sample (start ++ "my v = id xs[0]\n" ++ fixed ++ "v")
        (calls (ListSpan.allocateAs ks 3
          (.bind 4 (.call 5 1 (.index 6 ⟨3,1⟩ key)) (.read 4)) [e])) [0,1]
      sample (start ++ fixed ++ "id ys[0]")
        (calls (ListSpan.allocateAs ks 3 (.call 5 1 (.index 6 ⟨3,1⟩ key)) [e])) [0,1]
      sample ("my xs: list " ++ name ++ " = [" ++ src ++ ", 2]\n0")
        (fun _ => ⟨0,ListSpan.allocateAs ks 3 (.lit 6 (.num 0)) [e,.lit 5 (.num 2)]⟩) [0]
      sample ("my f x = [x, x]\nmy xs = f (" ++ src ++ ")\nmy ys: list " ++ name ++
          " = xs\nxs[1]")
        (fun _ => ⟨0,.bind 3 e (ListSpan.indexedAs ks 4 7 8 (.lit 9 (.num 1))
          [.read 3,.read 3])⟩) [0]
    sample ("my e = []\nmy a: list int = e\nmy b: list " ++ name ++ " = e\nb[0]")
      (fun _ => ⟨0,ListSpan.indexedAs ks 3 7 8 key []⟩) [0]
    sample ("my f x = []\nmy xs = f 1\nmy v = xs[0]\nmy a: list " ++ name ++ " = xs\nv")
      (fun _ => ⟨0,.bind 3 (.lit 1 (.num 1)) (.bind 4
        (ListSpan.indexedAs ks 4 7 8 key []) (.read 4))⟩) [0]

/-- All 120 orders of two initializers and three functions. The
    dependency calculus sees the references even when the empty list
    needs no slots. Accepted schedules also check the compiled calls. -/
def initialization : IO Unit := do
  let lines := #["my empty x = []", "my read i = xs[i]", "my outer i = read i",
    "my xs: list int = empty 1", "my v = outer 0"]
  for a in [0:2] do
    for b in [0:3] do
      for c in [0:4] do
        for d in [0:5] do
          let ids := ((([0].insertIdx a 1).insertIdx b 2).insertIdx c 3).insertIdx d 4
          let src := String.intercalate "\n" ((ids.map fun i => lines[i]!) ++ ["v"])
          let p : Yulang.EvaluationOrder.Program 5 := {
            position := fun i => ids.idxOf i.val
            body := fun
              | 0 => .lam .lit
              | 1 => .lam (.pair (.reference 3) (.bound 0))
              | 2 => .lam (.app (.reference 1) (.bound 0))
              | 3 => .app (.reference 0) .lit
              | _ => .app (.reference 2) .lit
          }
          if !(Fresh.Initialization.ordered p []).1 then
            reportCase src 65536 (some (Json.mkObj [("BeforeInitialization",.str "xs")]))
              none #[] #[] []
          else
            let read := if p.position 1 < p.position 2 then 1 else 2
            let outer := 3 - read
            sample src (fun
              | 0 => ⟨0,.bind 1 (.lit 2 (.num 1))
                  (.bind 3 (.call 4 outer (.lit 5 (.num 0))) (.read 3))⟩
              | i => if i = read then ⟨10,ListSpan.indexedAs [.int] 0 11 12 (.read 10) []⟩
                else ⟨20,.call 21 read (.read 20)⟩) [0,1,2]

/-- Private entries use only the dummy argument. Check which cell or
    range each erased call will load in the Rust image. -/
def captures (src : String) (m : Module) (first : Nat) (jobs : List Nat)
    (ranges : Array ListSpan := #[]) (incomplete : String := "x") : IO Unit := do
  let layout : Captured.Layout := ⟨first,jobs.length,ranges⟩
  if layout.jobs != jobs || m.names != List.range layout.limit || !layout.check then
    throw (IO.userError src)
  let result := Captured.produce layout m.defs
  let scalar := if ranges.isEmpty then Capture.prepare m 0 jobs else none
  if ranges.isEmpty && scalar.map Prod.snd != result.file.map Captured.File.returns then
    throw (IO.userError src)
  let some file := result.file | do
    let failure := if Capture.check (layout.expand m.defs) jobs then none else
      some (Json.mkObj [("BeforeInitialization",.str incomplete)])
    return ← reportCase src 65536 failure none #[] #[] []
  let mut entries := #[]
  let mut slots : Array (Nat × Json) := #[]
  let mut last := none
  for r in file.code.entries do
    let i := r.pc / 6
    if i < first || r.pc % 6 == Specialize.tag .bool then
      entries := entries.push (entry {r with calls := r.calls.filter (· / 6 < first)})
      if last != some i then
        for op in r.calls do
          let j := op / 6
          if j < first then continue
          let read := match layout.lookup j with
            | some span => Json.mkObj [("CapturedIndex",Json.mkObj
                [("start",toJson (span.start-first)),("count",toJson span.count)])]
            | none => Json.mkObj [("Capture",toJson (j-first))]
          slots := slots.push (i,read)
      last := some i
  let mut samples := #[]
  for n in [0,1,2,3,4,5,7,12] do
    let x := Captured.evaluate layout m.defs n
    if file.execute n != some x || x == .stuck then throw (IO.userError src)
    if let some (packed,_) := scalar then
      let some image := Specialize.unpack packed | throw (IO.userError src)
      if x != Capture.startUp (Capture.original m.defs jobs n) 0 .empty jobs ||
          x != Capture.startUp (Capture.loaded (Specialize.load image) n) 0 .empty jobs then
        throw (IO.userError src)
    samples := samples.push (toJson (n,outcome x))
  let ty := if file.returns.isEmpty then "never" else String.intercalate " | " (file.returns.map label)
  reportCase src 65536 none (some ty) samples entries [] (some (jobs.length,slots))

def capturedIndices : IO Unit := do
  let values := [("7",Expr.lit 8 (.num 7)),("true",.lit 8 (.bit true)),
    ("\"a\"",.lit 8 (.text "a")),("builtin::abort \"stop\"",.abort 8 (.lit 9 (.text "stop")))]
  let keys := [("0",Expr.lit 12 (.num 0)),("1",.lit 12 (.num 1)),("2",.lit 12 (.num 2)),
    ("(0 - 1)",.binary 12 .sub (.lit 13 (.num 0)) (.lit 14 (.num 1))),("true",.lit 12 (.bit true))]
  for (rhs,e) in values do
    for (arg,k) in keys do
      for (reader,body) in [("ys[i]",Expr.call 4 5 (.read 3)),
          ("ys[i] + 1",Expr.binary 6 .add (.call 4 5 (.read 3)) (.lit 7 (.num 1)))] do
        let d : Defs := fun
          | 0 => ⟨0,Capture.get 1 2 4⟩
          | 1 => ⟨3,body⟩
          | 2 => ⟨10,e⟩
          | 3 => ⟨11,.lit 15 (.num 9)⟩
          | _ => ⟨16,.call 17 1 k⟩
        let src := "my read i = " ++ reader ++ "\nmy xs = [" ++ rhs ++
          ", 9]\nmy ys = xs\nmy v = read " ++ arg ++ "\nv"
        captures src ⟨List.range 5,d⟩ 2 [2,3,4] #[⟨2,2⟩] "ys"
    let shared : Defs := fun
      | 0 => ⟨0,.binary 1 .add (Capture.get 2 3 5) (.call 4 2 (.lit 5 (.num 1)))⟩
      | 1 => ⟨6,.call 7 6 (.read 6)⟩
      | 2 => ⟨11,.call 12 6 (.read 11)⟩
      | 3 => ⟨10,e⟩
      | 4 => ⟨13,.lit 14 (.num 2)⟩
      | _ => ⟨15,.call 16 1 (.lit 17 (.num 0))⟩
    captures ("my left i = xs[i]\nmy xs = [" ++ rhs ++
        ", 2]\nmy ys = xs\nmy right i = ys[i]\nmy z = left 0\nz + (right 1)")
      ⟨List.range 6,shared⟩ 3 [3,4,5] #[⟨3,2⟩] "xs"
  let early : Defs := fun
    | 0 => ⟨0,Capture.get 1 2 2⟩
    | 1 => ⟨3,.call 4 5 (.read 3)⟩
    | 2 => ⟨5,.call 6 1 (.lit 7 (.num 0))⟩
    | 3 => ⟨8,.lit 9 (.num 1)⟩
    | _ => ⟨10,.lit 11 (.num 2)⟩
  captures "my v = read 0\nmy read i = xs[i]\nmy xs = [1, 2]\nv"
    ⟨List.range 5,early⟩ 2 [2,3,4] #[⟨3,2⟩] "xs"

  -- Two ranges, one built by an inlined function. Its argument
  -- is materialized once, before the two element cells.
  for (text,value) in [("41",Expr.lit 9 (.num 41)),("\"str\"",.lit 9 (.text "str")),
      ("builtin::abort \"arg\"",.abort 9 (.lit 10 (.text "arg")))] do
    for (op,combine) in [("add",true),("choose",false)] do
      let xs := Expr.call 4 7 (.read 3)
      let ys := Expr.call 5 8 (.read 3)
      let body := if combine then Expr.binary 6 .add xs ys
        else Expr.branch 6 (.binary 11 .eq (.read 3) (.lit 12 (.num 1))) xs ys
      let src := "my pair x = [1, x]\nmy " ++ op ++ " i = " ++
        (if combine then "xs[i] + ys[i]" else "if i == 1: xs[i] else: ys[i]") ++
        "\nmy xs = pair (" ++ text ++ ")\nmy ys = [2, 1]\n" ++ op ++ " 1"
      let d : Defs := fun
        | 0 => ⟨0,.call 1 1 (.lit 2 (.num 1))⟩
        | 1 => ⟨3,body⟩
        | 2 => ⟨8,value⟩
        | 3 => ⟨13,.lit 14 (.num 1)⟩
        | 4 => ⟨15,Capture.get 16 17 2⟩
        | 5 => ⟨18,.lit 19 (.num 2)⟩
        | _ => ⟨20,.lit 21 (.num 1)⟩
      captures src ⟨List.range 7,d⟩ 2 [2,3,4,5,6] #[⟨3,2⟩,⟨5,2⟩]
  -- A recursive index expression. Lookup adds no depth to the call.
  for (rhs,value) in [("1",Expr.lit 16 (.num 1)),("read 0",.call 16 1 (.lit 17 (.num 0)))] do
    let d : Defs := fun
      | 0 => ⟨0,.call 1 1 (.lit 2 (.num 3))⟩
      | 1 => ⟨3,.call 4 4 (.branch 5 (.binary 6 .eq (.read 3) (.lit 7 (.num 0)))
          (.lit 8 (.num 0)) (.call 9 1 (.binary 10 .sub (.read 3) (.lit 11 (.num 1)))))⟩
      | 2 => ⟨12,.lit 13 (.num 1)⟩
      | _ => ⟨15,value⟩
    let src := "my read i = xs[if i == 0: 0 else: read (i - 1)]\nmy xs = [1, " ++ rhs ++ "]\nread 3"
    captures src ⟨List.range 4,d⟩ 2 [2,3] #[⟨2,2⟩] "xs"

def captureOrders : IO Unit := do
  let lines := #["my down n = if n == 0: x + x else: down (n - 1)",
    "my outer n = down n","my x = 20 + 1","my answer = outer 2"]
  for a in [0:2] do
    for b in [0:3] do
      for c in [0:4] do
        let ids := (([0].insertIdx a 1).insertIdx b 2).insertIdx c 3
        let src := String.intercalate "\n" ((ids.map fun i => lines[i]!) ++ ["answer"])
        let down := if ids.idxOf 0 < ids.idxOf 1 then 1 else 2
        let x := if ids.idxOf 2 < ids.idxOf 3 then 3 else 4
        let defs : Defs := fun
          | 0 => ⟨0,Capture.get 1 2 (7-x)⟩
          | i => if i = down then ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
              (.binary 7 .add (Capture.get 8 9 x) (Capture.get 10 11 x))
              (.call 12 down (.binary 13 .sub (.read 3) (.lit 14 (.num 1))))⟩
            else if i < 3 then ⟨15,.call 16 down (.read 15)⟩
            else if i = x then ⟨17,.binary 18 .add (.lit 19 (.num 20)) (.lit 20 (.num 1))⟩
            else ⟨21,.call 22 (3-down) (.lit 23 (.num 2))⟩
        captures src ⟨[0,1,2,3,4],defs⟩ 3 [3,4]
  let values := [("1 + 2",Expr.binary 9 .add (.lit 10 (.num 1)) (.lit 11 (.num 2))),
    ("if true: 4 else: \"s\"",.branch 9 (.lit 10 (.bit true)) (.lit 11 (.num 4)) (.lit 12 (.text "s"))),
    ("builtin::abort \"stop\"",.abort 9 (.lit 10 (.text "stop"))),
    ("f 0",.call 9 1 (.lit 10 (.num 0)))]
  for (rhs,v) in values do
    for (src,body) in [("x",Capture.get 5 6 2),("x + i",Expr.binary 7 .add (Capture.get 5 6 2) (.read 4))] do
      let d : Defs := fun
        | 0 => ⟨0,.call 1 1 (.lit 2 (.num 3))⟩
        | 1 => ⟨4,body⟩
        | _ => ⟨8,v⟩
      captures ("my f i = " ++ src ++ "\nmy x = " ++ rhs ++ "\nf 3") ⟨[0,1,2],d⟩ 2 [2]

/-- Feed unresolved integer spellings to the SCC precision pass. Both
    compilers must choose the operator before producing the same entries. -/
def numericCase (src : String) (d : Defs) (names := [0]) : IO Unit := do
  let m : Module := ⟨names,d⟩
  let file := (Precision.compile m).1
  let reversed := (Precision.compile {m with names := names.reverse}).1
  if file.isSome != reversed.isSome then throw (IO.userError src)
  let some image := file | return ← reportCase src 65536 none none #[] #[] []
  let table := Specialize.load image
  let other := Specialize.load (reversed.getD [])
  let key := Specialize.key 0 .bool
  let some main := table.read key | throw (IO.userError src)
  let entries := (image.map fun e => entry (Specialize.record e)).toArray
  let mut samples := #[]
  for n in [0,1,2,4,7,12] do
    let v := Specialize.drive table n key (.bit false)
    if v != Specialize.drive other n key (.bit false) then throw (IO.userError src)
    samples := samples.push (toJson (n,outcome v))
  reportCase src 65536 none (some (shape (main.returns.contains ·))) samples entries []

/-- Full arm collection, including the input demand. Check both surface
    spellings, first-match order, non-tail recursion, and attempts to
    re-enter with a number in the gap between two consecutive integers. -/
def compareAgain : IO Unit := do
  let below : Again.Integer.Arm :=
    ⟨6,⟨none,some 0⟩,none,.term (.lit 20 (.num 0))⟩
  let step : Again.Integer.Arm :=
    ⟨21,⟨some 1,none⟩,none,.binary 35 .add (.term (.read 3))
      (.again 36 (.term (.binary 37 .sub (.read 3) (.lit 38 (.num 1)))))⟩
  let defs := fun (x : Int) (arms : List Again.Integer.Arm) => fun
    | 0 => Def.mk 0 (.call 1 1 (.lit 2 (.num x)))
    | _ => Def.mk 3 ((Again.Integer.lower 3 4 arms).lower 1)
  let rest : Again.Integer.Arm := {step with span := ⟨none,none⟩}
  for n in [0,1,3,8] do
    for again in ["'c.again","again 'c"] do
      numericCase ("case 'c " ++ toString n ++ ": ..0 -> 0, n -> n + " ++ again ++ " (n - 1)")
        (defs n [below,rest]) [0,1]
  for flag in [true,false] do
    let guarded : Again.Integer.Arm :=
      ⟨40,⟨some 0,some 2⟩,some (.lit 54 (.bit flag)),.term (.lit 55 (.num 7))⟩
    let endRow := {step with body := .term (.lit 56 (.num 8))}
    for n in [0,1,2,3] do
      numericCase ("case " ++ toString n ++ ": 0..2 if " ++ toString flag ++
        " -> 7, 1.. -> 8, ..0 -> 0") (defs n [guarded,endRow,below]) [0,1]
  for (src,arg) in [("0.5",Expr.lit 54 (.float (Number.toFloat (Number.fraction 1 2 (by decide))))),
      ("1 / 2",.binary 54 .div (.lit 55 (.num 1)) (.lit 56 (.num 2)))] do
    let loop := {below with body := .again 57 (.term arg)}
    numericCase ("case 'c 0: ..0 -> 'c.again (" ++ src ++ "), 1.. -> 0")
      (defs 0 [loop,{step with body := .term (.lit 58 (.num 0))}]) [0,1]

def numericCases : IO Unit := do
  let half := Expr.binary 2 .div (.lit 3 (.num 1)) (.lit 4 (.num 2))
  let one := Expr.lit 5 (.num 1)
  let zero := Expr.lit 5 (.num 0)
  let num := fun i x => Expr.lit i (.float (Number.toFloat (Rat.ofInt x)))
  let f := num 6 2
  for (src,body) in [
      ("(1 / 2) + 1",Expr.binary 1 .add half one),
      ("(1 / 2) * 2.0",.binary 1 .mul half f),
      ("(1 / 2) / 0",.binary 1 .div half zero),
      ("(1 / 2) == 2.0",.binary 1 .eq half f),
      ("(1 / 2) < 2.0",.binary 1 .less half f),
      ("(0.0 / 0) < 1",.binary 1 .less (.binary 2 .div (num 6 0) zero) one),
      ("(2.0 / 0) > 1",.binary 1 .greater (.binary 2 .div f zero) one),
      ("(-0.0) < 0",.binary 1 .less (.lit 6 (.float (Yulang.Binary64.zero true))) zero),
      ("(1 / 2) + \"s\"",.binary 1 .add half (.lit 5 (.text "s"))),
      ("0.0 / 0",.binary 1 .div (num 6 0) zero),
      ("2.0 / (-0.0)",.binary 1 .div f (.lit 5 (.float (Yulang.Binary64.zero true)))),
      ("(if true: 1 else: 2.0) / 0",
        .binary 1 .div (.branch 7 (.lit 8 (.bit true)) (.lit 9 (.num 1)) f) zero),
      ("(1 / 2) as float",.ascribe 1 [.float] half),
      ("9007199254740993 as float",.ascribe 1 [.float] (.lit 5 (.num 9007199254740993))),
      ("(1 / 2) as int",.ascribe 1 [.int] half)] do
    numericCase src (fun _ => ⟨0,body⟩)
  for (src,op) in [("+",Op.add),("-",.sub),("*",.mul),("/",.div),("==",.eq),("<",.less),(">",.greater)] do
    numericCase ("my id x = x\nid (1 / 2) " ++ src ++ " 1")
      (fun | 0 => ⟨0,.binary 1 op (.call 7 1 half) one⟩ | _ => ⟨8,.read 8⟩) [0,1]
  for n in [0,1,3,6] do
    for (src,x) in [("0.5",Expr.lit 7 (.float (Number.toFloat (Number.fraction 1 2 (by decide))))),
        ("1 / 2",.binary 7 .div (.lit 13 (.num 1)) (.lit 14 (.num 2)))] do
      numericCase ("my f n = if n == 0: " ++ src ++ " else: (f (n - 1)) + 1\nf " ++ toString n)
        (fun | 0 => ⟨0,.call 1 1 (.lit 2 (.num n))⟩
             | _ => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0))) x
               (.binary 8 .add (.call 9 1 (.binary 10 .sub (.read 3) (.lit 11 (.num 1))))
                 (.lit 12 (.num 1)))⟩) [0,1]

def cases : IO Unit := do
  numericCases
  compareAgain
  capturedIndices
  captureOrders
  initialization
  annotations
  indexed
  ReturnCalls.captured
  ReturnCalls.methods
  ReturnCalls.compare
  EnumCalls.compare
  EnumCalls.recursive
  EnumCalls.nested
  EnumCalls.caller
  Methods.compare
  Methods.multishot
  Methods.Roles.compare
  Methods.callers
  for (l,left) in choices 7 do
    for (r,right) in choices 9 do
      for (t,test) in [("true",Value.bit true),("false",.bit false),("0",.num 0)] do
        let d : Defs := fun
          | 0 => ⟨0,.call 1 1 (.call 2 2 (.lit 3 test))⟩
          | 1 => ⟨4,.read 4⟩
          | _ => ⟨5,.branch 6 (.read 5) left right⟩
        for body in ["if b: " ++ l ++ " else: " ++ r,
            "case b: false -> " ++ r ++ ", true -> " ++ l] do
          sample ("my id x = x\nmy pick b = " ++ body ++ "\nid (pick " ++ t ++ ")") d [0,1,2]
  for n in [0,1,4,5,12] do
    let d : Defs := fun
      | 0 => ⟨0,.call 1 1 (.lit 2 (.num n))⟩
      | 1 => parity 3 2 (.lit 10 (.text "even"))
      | _ => parity 11 1 (.abort 18 (.lit 19 (.text "odd")))
    sample ("my even n = if n == 0: \"even\" else: odd (n - 1)\n" ++
      "my odd n = if n == 0: builtin::abort \"odd\" else: even (n - 1)\neven " ++ toString n)
      d [0,1,2]
  for flag in [true,false] do
    let d : Defs := fun
      | 0 => ⟨0,.bind 1 (.call 2 2 (.lit 3 (.bit flag))) (.call 4 2 (.read 1))⟩
      | 1 => ⟨5,.read 5⟩
      | _ => ⟨6,.call 7 1 (.read 6)⟩
    sample ("my id x = x\nmy copy x = id x\nmy n = copy " ++ toString flag ++ "\ncopy n")
      d [0,1,2]

  for flag in [true,false] do
    let d : Defs := fun
      | 0 => ⟨0,.call 1 1 (.branch 2 (.lit 3 (.bit flag))
          (.call 4 1 (.binary 5 .add (.lit 6 (.num 9)) (.abort 7 (.lit 8 (.text "bad")))))
          (.call 9 1 (.lit 10 (.text "kept"))))⟩
      | _ => ⟨11,.read 11⟩
    sample ("my id x = x\nid (if " ++ toString flag ++
      ": id (9 + (builtin::abort \"bad\")) else: id \"kept\")") d [0,1]
  sample "my id x = x\nid (builtin::abort \"bad\")" (fun
    | 0 => ⟨0,.call 1 1 (.abort 2 (.lit 3 (.text "bad")))⟩
    | _ => ⟨4,.read 4⟩) [0,1]

end Fresh.Interval.UnionFlow.Export

def main := Fresh.Interval.UnionFlow.Export.cases
