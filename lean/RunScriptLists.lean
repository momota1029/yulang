import Fresh.ScriptList
import Fresh.ScriptFair
import Fresh.ScriptBind
import Fresh.ScriptHandlerState
import Fresh.ScriptQueue
import Lean.Data.Json

/-! All finite search trees through height two, with rejection, two
    distinct values, and an observable write at every visited node. -/
namespace Fresh.ScriptList.Compare
open Effect Logic
open Lean (Json toJson)

def s : Search 0 := ⟨raw ⟨0,0⟩,raw ⟨0,1⟩,by
  intro h
  have := congrArg (fun m => m.key.op) h
  contradiction⟩

def output : Mark 0 := raw ⟨1,0⟩

inductive Plan where
  | result (x : Nat)
  | miss
  | choice (l r : Plan)

def plans : Nat → List Plan
  | 0 => [.result 1,.result 2,.miss]
  | n+1 =>
    let branch := plans n
    plans 0 ++ branch.flatMap (fun l => branch.map (.choice l))

def Plan.trace : Plan → Trace 0 Nat
  | .result x => .ask output x fun _ => .ret x
  | .miss => .ask output 0 fun _ => .ask s.reject 0 fun _ => .ret 0
  | .choice l r => .ask output 3 fun _ => .ask s.pick 0 fun bit =>
      if bit = 0 then l.trace else r.trace

def Plan.source : Plan → String
  | .result x => "{say " ++ toString x ++ "; " ++ toString x ++ "}"
  | .miss => "{say 0; flip::reject()}"
  | .choice l r => "{say 3; if flip::coin() " ++ l.source ++ " else " ++ r.source ++ "}"

def observe : Trace 0 (List Nat) → Option (List Nat × List Nat)
  | .ret xs => some ([],xs)
  | .ask k x f => do
    if k ≠ output then none else
      let (ws,xs) ← observe (f 0)
      return (x::ws,xs)

def header := "act flip:\n    our coin: () -> bool\n    our reject: () -> never\n" ++
  "our all_paths(action: [flip] _) = catch action:\n" ++
  "    flip::coin(), k -> all_paths(k true) + all_paths(k false)\n" ++
  "    flip::reject(), _ -> []\n    v -> [v]\n"

def examples : IO Unit := do
  for plan in plans 2 do
    let some (writes,answers) := observe (Logic.collect s plan.trace)
      | throw (IO.userError "unexpected residual operation")
    let source := header ++ "my xs = all_paths " ++ plan.source ++
      "\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"
    IO.println (Json.mkObj [("source",toJson source),("writes", toJson writes),
      ("answers",toJson answers)]).compress

/-- At most seven node writes and four yields, followed by exhaustion.
    Mark the moment of each observation, including repeated empty ones.
    A fifth yield or an unexpected residual operation fails the check. -/
def observations : Nat → Nat → Tasks 0 Nat → Option (List Nat × List Nat)
  | 0, _, _ => none
  | fuel+1, count, tasks => do
    match Logic.msplit s tasks with
    | .endOfSearch => return (List.replicate count 4,[])
    | .yield x rest =>
      if count ≤ 1 then none else
        let (ws,xs) ← observations fuel (count-1) rest
        return ((x+10)::ws,x::xs)
    | .request o p k =>
      if o ≠ output then none else
        let (ws,xs) ← observations fuel count (k 0)
        return (p::ws,xs)

def consumer (decls action : String) (more : Nat) : String := Id.run do
  let mut src := decls ++ "my report item = case item:\n" ++
    "    :none -> {say 4; []}\n    :some (x, _) -> {say (x+10); [x]}\n" ++
    "my part0 = msplit " ++ action ++ "\nmy result0 = report part0\n"
  let mut results := "result0"
  for i in [:more] do
    results := results ++ s!" + result{i+1}"
    src := src ++ s!"my part{i+1} = case part{i}:\n" ++
      "    :none -> :none\n    :some (_, rest) -> msplit(rest())\n" ++
      s!"my result{i+1} = report part{i+1}\n"
  return src ++ "my xs = " ++ results ++ "\n" ++
    "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def splits : IO Unit := do
  let program ← IO.FS.readFile "../examples/playground/msplit.yu"
  let [decls,_] := program.splitOn "my digit ()" | throw (IO.userError "missing split program")
  for plan in plans 2 do
    let some (writes,answers) := observations 12 5 [fun _ => plan.trace]
      | throw (IO.userError "unexpected search observation")
    let action := (plan.source.replace "flip::coin" "search::pick").replace "flip::reject" "search::reject"
    IO.println (Json.mkObj [("source",toJson (consumer decls action 4)),("writes",toJson writes),
      ("answers",toJson answers)]).compress

def finite : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => [] :: [1,2].flatMap (fun x => (finite d).map (x :: ·))

def sequenceSource : List Nat → String
  | [] => "empty"
  | [x] => "(leaf " ++ toString x ++ ")"
  | x::xs => "(append (leaf " ++ toString x ++ ") " ++ sequenceSource xs ++ ")"

def streams : List (String × Logic.Stream Nat) :=
  (finite 3).map (fun xs => (sequenceSource xs,fun i => xs[i]?)) ++
  [("(count 3)",fun i => some (i+3)),("(count 30)",fun i => some (i+30))]

/-- Seven observations cover exhaustion of both finite inputs. The
    producer writes before yielding. The consumer marks every split. -/
def fair : IO Unit := do
  let program ← IO.FS.readFile "../examples/playground/interleave.yu"
  let [decls,_] := program.splitOn "my naturals" | throw (IO.userError "missing interleave")
  let header := decls ++ "my leaf x () = {say x; x}\n" ++
    "my count x () = {say x; if search::pick(): x else: count (x+1) ()}\n"
  for (leftSrc,l) in streams do
    for (rightSrc,r) in streams do
      let slots : ScriptHandler.Cells (Logic.Stream Nat) := fun i => if i = 0 then l else r
      let observed := (List.range 7).map (ScriptFair.observe 0 1 2 slots)
      let answers := observed.filterMap id
      let writes := observed.flatMap fun v => match v with
        | some x => [x,x+10]
        | none => [4]
      let source := consumer header ("(interleave " ++ leftSrc ++ " " ++ rightSrc ++ " ())") 6
      IO.println (Json.mkObj [("source",toJson source),("writes",toJson writes),
        ("answers",toJson answers)]).compress

def bindCase (header outer row : String) (answers : Logic.Stream Nat) : IO Unit := do
  let action := "(fair_bind " ++ outer ++ " (\\n -> " ++ row ++ ") ())"
  let source := consumer header action 7
  let observed := (List.range 8).map answers
  let writes := observed.flatMap fun v => match v with
    | some x => [x,x+10]
    | none => [4]
  IO.println (Json.mkObj [("source",toJson source),("writes",toJson writes),
    ("answers",toJson (observed.filterMap id))]).compress

/-- Finite outer searches permit arbitrary empty rows. The final
    cases use the productive infinite model with no finite row bound. -/
def bindings : IO Unit := do
  let program ← IO.FS.readFile "../examples/playground/fair-bind.yu"
  let [decls,_] := program.splitOn "my naturals" | throw (IO.userError "missing fair_bind")
  let header := decls ++ "my leaf x () = {say x; x}\n" ++
    "my count x () = {say x; if search::pick(): x else: count (x+1) ()}\n" ++
    "my inputs x () = if search::pick(): x else: inputs (x+1) ()\n"
  let options : List (String × Logic.Stream Nat) :=
    (finite 2).map (fun xs => (sequenceSource xs,fun i => xs[i]?)) ++
      [("(count 20)",fun i => some (20+i))]
  for xs in finite 3 do
    let outer := (sequenceSource xs).replace "leaf" "pure"
    for (a,l) in options do
      for (b,r) in options do
        let rows := fun i => if xs[i]? == some 1 then l else r
        let row := "if n==1: " ++ a ++ "() else: " ++ b ++ "()"
        bindCase header outer row (Logic.bindRows rows xs.length)
  for base in [0,3,5] do
    let rows := fun (i j : Nat) => some ((i+base)*10+j)
    bindCase header s!"(inputs {base})" "count (n*10) ()" (ScriptBind.infinite rows)

/-- Evaluate the computation once, store a pair per result, and read
    the two fields back through the library iterator and pattern binder. -/
def columns : IO Unit := do
  for plan in plans 2 do
    let some (writes,answers) := observe (Logic.collect s plan.trace)
      | throw (IO.userError "unexpected residual operation")
    let action := (plan.source.replace "flip::coin" "nondet::branch").replace
      "flip::reject" "nondet::reject"
    let source := "my pairs = nondet::list: {my n = " ++ action ++ "; (n, 7)}\n" ++
      "my xs = {my (a,b) = each pairs; a*10+b}.list\n" ++
      "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"
    IO.println (Json.mkObj [("source",toJson source),("writes",toJson writes),
      ("answers",toJson (answers.map fun x => x * 10 + 7))]).compress

/-- Encode the path in a parameter, and write the parent path after
    both children. This observes both argument passing and restoration
    of a non-tail caller. Leaf writes are still forwarded unchanged. -/
def numbered : ScriptHandlerState.Handler 0 1 Nat Nat (List Nat) where
  accepts op _ _ := op == s.pick || op == s.reject
  value x args := .ret [args 0 * 10 + x]
  arm op _ args _ recur :=
    if op = s.reject then .ret []
    else (recur 0 (fun _ => 2 * args 0)).bind fun l =>
      (recur 1 (fun _ => 2 * args 0 + 1)).bind fun r =>
        .ask output (100 + args 0) fun _ => .ret (l ++ r)

def state (pipe : Bool) : IO Unit := do
  let arms := if pipe then
    "        my left = k true | paths\n        my right = k false | paths\n" ++
    "        my l = left (2*path)\n        my r = 2*path+1 | right\n"
  else
    "        my l = paths(k true, 2*path)\n        my r = paths(k false, 2*path+1)\n"
  let prefixCode := "act flip:\n    our coin: () -> bool\n    our reject: () -> never\n" ++
    "our paths(action: [flip] _, path: int) = catch action:\n" ++
    "    flip::coin(), k ->\n" ++ arms ++
    "        say (100+path)\n        l + r\n" ++
    "    flip::reject(), _ -> []\n    v -> [path*10+v]\n"
  for plan in plans 2 do
    let some (writes,answers) := observe (ScriptHandlerState.run numbered plan.trace (fun _ => 1))
      | throw (IO.userError "unexpected residual operation")
    let start := if pipe then "my start = " ++ plan.source ++ " | paths\nmy xs = start 1\n"
      else "my xs = paths(" ++ plan.source ++ ", 1)\n"
    let source := prefixCode ++ start ++
      "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"
    IO.println (Json.mkObj [("source",toJson source),("writes",toJson writes),
      ("answers",toJson answers)]).compress

-- The depth-two corpus issues at most seven writes. Observe each
-- external effect, then reply while preserving the current queue.
def first : Nat → Trace 0 Nat → Tasks 0 Nat → Option (List Nat × List Nat)
  | 0, _, _ => none
  | fuel+1, t, tasks => do
    match ScriptQueue.once s t tasks with
    | .done answer => some ([], answer.toList)
    | .request op x k rest =>
      if op != output then none else
        let (writes,answers) ← first fuel (k 0) rest
        return (x::writes,answers)

def queue : IO Unit := do
  for plan in plans 2 do
    let some (writes,answers) := first 8 plan.trace []
      | throw (IO.userError "unexpected request or depth")
    let action := (plan.source.replace "flip::coin" "nondet::branch").replace
      "flip::reject" "nondet::reject"
    let source := "my item = once " ++ action ++ "\n" ++
      "my xs = case item: opt::nil -> [], opt::just x -> [x]\n" ++
      "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"
    IO.println (Json.mkObj [("source",toJson source),("writes",toJson writes),
      ("answers",toJson answers)]).compress

end Fresh.ScriptList.Compare

def main (args : List String) : IO Unit :=
  match args with
  | [] => Fresh.ScriptList.Compare.examples
  | ["--columns"] => Fresh.ScriptList.Compare.columns
  | ["--once"] => Fresh.ScriptList.Compare.queue
  | ["--state"] => Fresh.ScriptList.Compare.state false
  | ["--state-pipe"] => Fresh.ScriptList.Compare.state true
  | ["--msplit"] => Fresh.ScriptList.Compare.splits
  | ["--interleave"] => Fresh.ScriptList.Compare.fair
  | ["--bind"] => Fresh.ScriptList.Compare.bindings
  | _ => throw (IO.userError "usage: RunScriptLists.lean [--columns|--once|--state|--state-pipe|--msplit|--interleave|--bind]")
