import Yulang.QualifiedCall

/-! Compare a curried Pick method with the regular CLI. In the kernel
a one-field wrapper has the layout of its field. Each forwarding method
therefore returns its child's function unchanged. -/
open Yulang Yulang.UnifiedInference
open DictionaryParameters QualifiedExecution
open Roles (Goal Impl)
open Roles.Examples (int list)
open RecursiveExecution.Stream (protocol)
open OperationalTyping (Env)

private def pick (x : Roles.Term) : Goal := ⟨0, [x, int]⟩
private def leaf : Impl := ⟨0, [int,int], [], 0⟩
private def alternate : Impl := { leaf with key := 2 }
private def wrapper : Impl := ⟨0, [list (.var 0),int], [pick (.var 0)], 1⟩
private def withOutput (i : Impl) : Roles.AssocImpl := ⟨i, [(0,int)], by decide⟩

private def library : Roles.AssocEnv :=
  ⟨[withOutput leaf, withOutput alternate, withOutput wrapper], by
    intro i m j h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m h
    rcases m with rfl | rfl | rfl <;> rcases h with rfl | rfl | rfl <;> rfl⟩

private def project {T : Type} (i : Impl) (base : T) (rows : Fin i.constraints.length → T) :=
  if h : 0 < i.constraints.length then rows ⟨0,h⟩ else base

private def database (ask : Bool) : Decls 1 Nat Nat :=
  { Call.db with
    core := { Call.db.core with roles := { Call.db.core.roles with
      roles := fun _ => { Call.db.core.roles.roles 0 with
        arity := 2
        defaultsScoped := by
          intro k rhs h
          change (if k = 0 then some none else none) = some (some rhs) at h
          split at h <;> simp_all } } }
    library := library
    decreasing := by
      intro i h
      simp [library, Roles.AssocEnv.cores, withOutput] at h
      rcases h with rfl | rfl | rfl
      · simp [Roles.Impl.WellFormed, leaf]
      · simp [Roles.Impl.WellFormed, alternate, leaf]
      · intro q m
        have e : q = pick (.var 0) := by simpa [wrapper] using m
        subst q
        simp [wrapper, pick, list, int, Roles.argsSize, Roles.Term.size,
          Roles.argsOccurrences, Roles.Term.occurrences]
    layout := fun _ => .arrow .atom (.arrow .atom .atom)
    effects := fun i _ => project i (Call.result ask).2
    body := fun i => some (.finish (.last (if i.key = 1 then .var 0 else
      .lam .atom (.lam .atom (if ask then .request 7 (.var 1) else .var 1))))) }

private theorem valid (ask : Bool) : ValidDecls (database ask) := by
  refine ⟨⟨fun _ h => (by cases h), fun _ => ⟨none,rfl⟩⟩, ?_⟩
  intro i m
  change i ∈ [withOutput leaf, withOutput alternate, withOutput wrapper] at m
  simp at m
  rcases m with rfl | rfl | rfl <;>
    simp [Roles.AssocHeadVars, Roles.AssocDeclared, Roles.AssocComplete, database,
      Call.db, withOutput, alternate, leaf, wrapper, int, Roles.Term.occurrences, Roles.argsOccurrences]

private theorem projection (i : Impl) (ask : Bool) (r : Fin i.constraints.length → Bool) :
    (database ask).effects i (fun _ => int) (fun j => (Call.result (r j)).2) =
      (Call.result (project i ask r)).2 := by
  change project (T := RecursiveRows.SetRow 1 Nat) i (Call.result ask).2 (fun j => (Call.result (r j)).2) = _
  unfold project
  split <;> rfl

private def client : Source 1 Nat Nat :=
  ⟨[pick (.var 0)], .finish (.last (.app (.app (.var 0) (.lit 9)) (.lit 1)))⟩

private def tag : Nat → Roles.Term
  | 0 => int
  | n+1 => list (tag n)

private def probe (ask : Bool) (depth : Nat) (reply : Nat) : Option (Bool × Nat) :=
  let δ := database ask
  let σ := { Call.caller ask with nominal := fun _ => tag depth, visible := fun i => i.key != 2 }
  let goal := pick (tag depth)
  let execution := infer δ protocol [] [] client
  match execution with
  | none => none
  | some out => do
    let qs := closure δ σ [pick (.var 0), pick (.var 0)]
    guard (qs.length == depth + 1 && qs.contains goal)
    let mut rows : List (Goal × Bool) := []
    for g in qs.mergeSort before |>.reverse do
      let [i] := Roles.candidates (scope δ σ).cores g | none
      let value ← Roles.assocOf (scope δ σ) δ.core.roles.roles (decreasing δ σ) g 0
      guard (value == int)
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
        guard (declared && mark.key == 7 && mark.weights 0 == 0 && arg == 9)
        let .pure (some n) := resume reply | none
        return (declared,n)
      | _ => none
    else none

private def source (ask : Bool) (depth reply : Nat) : String := Id.run do
  let mut v := "inner {x:9}"
  for _ in [:depth] do v := "wrapper {x:" ++ v ++ "}"
  let row := if ask then "[ask]" else "[]"
  let body := if ask then "ask::get p.x" else "p.x"
  let tail := if ask then s!"catch probe(): ask::get x,k -> k {reply}" else "probe()"
  return "act ask:
    our get: int -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=" ++ row ++ "
        our p.pick i=" ++ body ++ "
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where Pick('a,int,value=int,effects='e):
    type value=int
    type effects='e
    our p.pick i=p.x.pick i
our at c i=c.pick i
our probe ()=at (" ++ v ++ ") 1
" ++ tail ++ "\n"

private def negative (cli : String) (file : System.FilePath) (depth : Nat) (overlap : Bool) :
    IO Unit := do
  let δ := database true
  let σ := { Call.caller true with
    nominal := fun _ => tag depth
    visible := fun i => overlap || i.key == 1 }
  let some out := infer δ protocol [] [] client | throw (IO.userError "client did not elaborate")
  let decision := Roles.resolve (scope δ σ).cores (decreasing δ σ) (pick (tag depth))
  let cause ← match decision with
    | .noImpl => pure "Unknown"
    | .ambiguous => pure "Ambiguous"
    | .resolved => throw (IO.userError "unexpected Lean resolution")
  unless (run δ [] out σ Env.nil 1).isNone do
    throw (IO.userError "missing child was treated as a value")
  let x := source true depth 17
  let absent := " with:\n    impl Pick int:\n        type value=int\n        type effects=[ask]\n        our p.pick i=ask::get p.x"
  let extra := "impl Pick inner int:\n    type value=int\n    type effects=[ask]\n    our p.pick i=ask::get p.x\n"
  let text := if overlap then x.replace "struct wrapper" (extra ++ "struct wrapper")
    else x.replace absent ""
  IO.FS.writeFile file text
  let got ← IO.Process.output {cmd := cli, args := #["check","--types",file.toString]}
  unless got.exitCode == 1 && got.stdout.isEmpty &&
      got.stderr.endsWith (": " ++ cause ++ "(\"Pick\")\n") do
    throw (IO.userError s!"{depth} {cause} {got.stdout}{got.stderr}")
  IO.println s!"{depth},true,,{cause}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected the path to the Y3 CLI")
  IO.println "depth,ask,reply,result"
  IO.FS.withTempDir fun dir => do
    let file := dir / "probe.yu"
    for depth in [0,1,2,3,4,8,16] do
      for ask in [false,true] do
        for reply in (if ask then [17,42] else [0]) do
          let some (effect,value) := probe ask depth reply | throw (IO.userError "Lean link failed")
          let row := if effect then "[ask] " else ""
          let expected := "at: 'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)\n" ++
            "probe: () -> " ++ row ++ "int\n"
          IO.FS.writeFile file (source ask depth reply)
          let check ← IO.Process.output {cmd := cli, args := #["check","--types",file.toString]}
          let run ← IO.Process.output {cmd := cli, args := #["run","--print-roots",file.toString]}
          unless check.exitCode == 0 && check.stdout == expected && check.stderr.isEmpty &&
              run.exitCode == 0 && run.stdout == s!"run roots [{value}]\n" && run.stderr.isEmpty do
            throw (IO.userError s!"{depth} {ask} {reply} {check.stdout}{check.stderr}{run.stdout}{run.stderr}")
          IO.println s!"{depth},{ask},{reply},{value}"
      if depth > 0 then
        negative cli file depth false
        negative cli file depth true
