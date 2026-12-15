import Yulang.QualifiedCall
import Yulang.AssociatedOutputs
import Yulang.ReceiverIndex

/-! Compare unary and curried Pick methods with the regular CLI. In the kernel
a one-field wrapper has the layout of its field. Each forwarding method
therefore returns its child's function unchanged. -/
open Yulang Yulang.UnifiedInference
open DictionaryParameters QualifiedExecution
open Roles (Goal Impl)
open Roles.Examples (int list)
open RecursiveExecution.Stream (protocol)
open OperationalTyping (Env)

private def pick (unary : Bool) (x : Roles.Term) : Goal :=
  ⟨0, if unary then [x] else [x,int]⟩
private def leaf (u : Bool) : Impl := ⟨0, (pick u int).args, [], 0⟩
private def alternate (u : Bool) : Impl := { leaf u with key := 2 }
private def wrapper (u : Bool) : Impl :=
  ⟨0, (pick u (list (.var 0))).args, [pick u (.var 0)], 1⟩
-- A one-field result struct, like a wrapper receiver, erases to
-- its field for execution. Its identity remains in every dictionary.
private def withOutput (head : Nat) (i : Impl) : Roles.AssocImpl :=
  ⟨i, [(0,.app head [])], by simp⟩

private def library (u : Bool) (head : Nat) : Roles.AssocEnv :=
  ⟨[withOutput head (leaf u), withOutput head (alternate u), withOutput head (wrapper u)], by
    intro i m j h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m h
    rcases m with rfl | rfl | rfl <;> rcases h with rfl | rfl | rfl <;> rfl⟩

private def project {T : Type} (i : Impl) (base : T) (rows : Fin i.constraints.length → T) :=
  if h : 0 < i.constraints.length then rows ⟨0,h⟩ else base

private def database (u ask : Bool) (head : Nat) : Decls 1 Nat Nat :=
  { Call.db with
    core := { Call.db.core with roles := { Call.db.core.roles with
      roles := fun _ => { Call.db.core.roles.roles 0 with
        arity := if u then 1 else 2
        defaultsScoped := by
          intro k rhs h
          change (if k = 0 then some none else none) = some (some rhs) at h
          split at h <;> simp_all } } }
    library := library u head
    decreasing := by
      intro i h
      simp [library, Roles.AssocEnv.cores, withOutput] at h
      rcases h with rfl | rfl | rfl
      · simp [Roles.Impl.WellFormed, leaf]
      · simp [Roles.Impl.WellFormed, alternate, leaf]
      · intro q m
        have e : q = pick u (.var 0) := by simpa [wrapper] using m
        subst q
        cases u <;> simp [wrapper, pick, list, int, Roles.argsSize, Roles.Term.size,
          Roles.argsOccurrences, Roles.Term.occurrences]
    layout := fun _ => if u then .arrow .atom .atom else .arrow .atom (.arrow .atom .atom)
    effects := fun i _ => project i (Call.result ask).2
    body := fun i => some (.finish (.last (if i.key = 1 then .var 0 else
      if u then .lam .atom (if ask then .request 7 (.var 0) else .var 0) else
      .lam .atom (.lam .atom (if ask then .request 7 (.var 1) else .var 1))))) }

private theorem valid (u ask : Bool) (head : Nat) : ValidDecls (database u ask head) := by
  refine ⟨⟨fun _ h => (by cases h), fun _ => ⟨none,rfl⟩⟩, ?_⟩
  intro i m
  change i ∈ [withOutput head (leaf u), withOutput head (alternate u), withOutput head (wrapper u)] at m
  simp at m
  rcases m with rfl | rfl | rfl <;> cases u <;>
    simp [Roles.AssocHeadVars, Roles.AssocDeclared, Roles.AssocComplete, database,
      Call.db, withOutput, alternate, leaf, wrapper, pick, int, Roles.Term.occurrences, Roles.argsOccurrences]

private theorem projection (head : Nat) (i : Impl) (u ask : Bool) (r : Fin i.constraints.length → Bool) :
    (database u ask head).effects i (fun _ => int) (fun j => (Call.result (r j)).2) =
      (Call.result (project i ask r)).2 := by
  change project (T := RecursiveRows.SetRow 1 Nat) i (Call.result ask).2 (fun j => (Call.result (r j)).2) = _
  unfold project
  split <;> rfl

private def client (u : Bool) : Source 1 Nat Nat :=
  ⟨[pick u (.var 0)], .finish (.last (if u then .app (.var 0) (.lit 9) else .app (.app (.var 0) (.lit 9)) (.lit 1)))⟩

private def tag : Nat → Roles.Term
  | 0 => int
  | n+1 => list (tag n)

-- The second lambda reads the ordinary argument, not the erased
-- receiver. The unique head and every prerequisite still have arity 1.
private def ordinaryDB (ask : Bool) (head : Nat) : Decls 1 Nat Nat :=
  { database true ask head with
    layout := fun _ => .arrow .atom (.arrow .atom .atom)
    arguments := fun _ => [.base .int]
    body := fun i => some (.finish (.last (if i.key = 1 then .var 0 else
      .lam .atom (.lam .atom (if ask then .request 7 (.var 0) else .var 0))))) }

private theorem ordinary_valid (ask : Bool) (head : Nat) :
    ValidDecls (ordinaryDB ask head) := valid true ask head

private def probe (head : Nat) (u ask : Bool) (depth : Nat) (reply : Nat)
    (ordinary : Bool) : Option (Bool × Nat) :=
  let δ := if ordinary then ordinaryDB ask head else database u ask head
  let σ := { Call.caller ask with nominal := fun _ => tag depth, visible := fun i => i.key != 2 }
  let goal := pick u (tag depth)
  let src := if ordinary then { client false with requires := [pick true (.var 0)] } else client u
  let execution := infer δ protocol [] [] src
  match execution with
  | none => none
  | some out => do
    let qs := closure δ σ [pick u (.var 0), pick u (.var 0)]
    guard (qs.length == depth + 1 && qs.contains goal)
    let idx := ReceiverIndex.compile (scope δ σ).cores
    let mut rows : List (Goal × Bool) := []
    for g in qs.mergeSort before |>.reverse do
      let [i] := Roles.candidates (scope δ σ).cores g | none
      let value ← Roles.assocOf (scope δ σ) δ.core.roles.roles (decreasing δ σ) g 0
      let selected ← ReceiverIndex.select (scope δ σ) idx g
      guard (selected.impl == i && value == .app head [] &&
        Roles.assocValue selected (δ.core.roles.roles g.role) g 0 == some value)
      let row ← project i (some ask) (fun j =>
        rows.lookup (i.constraints[j].subst (premises i g)))
      rows := (g, row) :: rows
    let declared ← rows.lookup goal
    let computation ← run δ [] out σ Env.nil 1
    if eq : out.client.layout = .atom then
      let actual := cast (congrArg (fun l : FieldInference.Layout =>
        PartialEvaluation.Result 1 Nat Nat l.shape) eq) computation
      match actual with
      | .pure (some n) => guard (!declared); return (declared,n)
      | .request mark arg resume =>
        guard (declared && mark.key == 7 && mark.weights 0 == 0 && arg == (if ordinary then 1 else 9))
        let .pure (some n) := resume reply | none
        return (declared,n)
      | _ => none
    else none

private def source (u ask : Bool) (depth reply : Nat) (instances : Nat := 1) (nominal ordinary : Bool := false) : String := Id.run do
  let mut v := "inner {x:9}"
  for _ in [:depth] do v := "wrapper {x:" ++ v ++ "}"
  let row := if ask then "[ask]" else "[]"
  let payload := if ordinary then "i" else "p.x"
  let body := if ask then "ask::get " ++ payload else payload
  let value := if nominal then "tag" else "int"
  let decl := if nominal then "struct tag {field:int}\n" else ""
  let body := if nominal then "tag {field:(" ++ body ++ ")}" else body
  let call := if nominal then "probe().field" else "probe()"
  let tail := if ask then s!"catch {call}: ask::get x,k -> k {reply}" else call
  let key := if u then "" else " int"
  let arg := if u && !ordinary then "" else " i"
  let params := if u then "" else " 'k"
  let arrow := if ordinary then "int -> " else if u then "" else "'k -> "
  let clause := if u then "" else "int,"
  let actual := if u && !ordinary then "" else " 1"
  let first := if instances == 0 then "" else
    s!" with:\n    impl Pick{key}:\n        type value={value}\n        type effects={row}\n        our p.pick{arg}={body}"
  let extra := if instances < 2 then "" else
    s!"impl Pick inner{key}:\n    type value={value}\n    type effects={row}\n    our p.pick{arg}={body}\n"
  return s!"act ask:
    our get: int -> int
role Pick 'c{params}:
    type value
    type effects
    our c.pick: {arrow}[effects] value
{decl}struct inner \{x:int}{first}
{extra}struct wrapper 'a \{x:'a}
impl Pick (wrapper 'a){key} where Pick('a,{clause}value={value},effects='e):
    type value={value}
    type effects='e
    our p.pick{arg}=p.x.pick{arg}
our at c{arg}=c.pick{arg}
our probe ()=at ({v}){actual}
{tail}\n"

private def negative (u : Bool) (cli : String) (file : System.FilePath) (depth : Nat) (overlap : Bool) :
    IO Unit := do
  let δ := database u true 0
  let σ := { Call.caller true with
    nominal := fun _ => tag depth
    visible := fun i => overlap || i.key == 1 }
  let some out := infer δ protocol [] [] (client u) | throw (IO.userError "client did not elaborate")
  let decision := Roles.resolve (scope δ σ).cores (decreasing δ σ) (pick u (tag depth))
  let idx := ReceiverIndex.compile (scope δ σ).cores
  let g := pick u (tag depth)
  unless ReceiverIndex.lookup idx g == Roles.candidates (scope δ σ).cores g do
    throw (IO.userError "receiver index changed diagnostic candidates")
  let cause ← match decision with
    | .noImpl => pure "Unknown"
    | .ambiguous => pure "Ambiguous"
    | .resolved => throw (IO.userError "unexpected Lean resolution")
  unless (run δ [] out σ Env.nil 1).isNone do
    throw (IO.userError "missing child was treated as a value")
  IO.FS.writeFile file (source u true depth 17 (if overlap then 2 else 0))
  let got ← IO.Process.output {cmd := cli, args := #["check","--types",file.toString]}
  unless got.exitCode == 1 && got.stdout.isEmpty &&
      got.stderr.endsWith (": " ++ cause ++ "(\"Pick\")\n") do
    throw (IO.userError s!"{depth} {cause} {got.stdout}{got.stderr}")
  IO.println s!"{u},{depth},true,,{cause}"

def main (args : List String) : IO Unit := do
  let (cli, nominal, ordinary) ← match args with
    | [cli] => pure (cli, false, false)
    | [cli, "--nominal"] => pure (cli, true, false)
    | [cli, "--ordinary"] => pure (cli, false, true)
    | _ => throw (IO.userError "expected CLI [--nominal | --ordinary]")
  IO.println "unary,depth,ask,reply,result"
  IO.FS.withTempDir fun dir => do
    let file := dir / "probe.yu"
    for u in (if ordinary then [true] else [true,false]) do
      for depth in [0,1,2,3,4,8,16] do
        for ask in [false,true] do
          for reply in (if ask then [17,42] else [0]) do
            let some (effect,value) := probe (if nominal then 4 else 0) u ask depth reply ordinary | throw (IO.userError "Lean link failed")
            let row := if effect then "[ask] " else ""
            let expected := (if ordinary then "at: 'a -> int -> ['e] 'b where 'a: Pick(value = 'b, effects = 'e)\n"
              else if u then "at: 'a -> ['e] 'b where 'a: Pick(value = 'b, effects = 'e)\n"
              else "at: 'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)\n") ++
              "probe: () -> " ++ row ++ (if nominal then "tag\n" else "int\n")
            IO.FS.writeFile file (source u ask depth reply 1 nominal ordinary)
            let check ← IO.Process.output {cmd := cli, args := #["check","--types",file.toString]}
            let run ← IO.Process.output {cmd := cli, args := #["run","--print-roots",file.toString]}
            unless check.exitCode == 0 && check.stdout == expected && check.stderr.isEmpty &&
                run.exitCode == 0 && run.stdout == s!"run roots [{value}]\n" && run.stderr.isEmpty do
              throw (IO.userError s!"{depth} {ask} {reply} {check.stdout}{check.stderr}{run.stdout}{run.stderr}")
            IO.println s!"{u},{depth},{ask},{reply},{value}"
        if !nominal && !ordinary && depth > 0 then
          negative u cli file depth false
          negative u cli file depth true
