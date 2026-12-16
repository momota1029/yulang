import Yulang.ProductOperations

/-! Compare the same generated product operations through the qualified
kernel and through the CLI. Inputs use a local binding, the operation is
not the first slot, and the arm can refer to the binding after opening k. -/
open Yulang Yulang.UnifiedInference
open QualifiedExecution QualifiedExecution.ProductPackets
open OperationalTyping (Shape)
open InfiniteRowHygiene (emptyRow)

private def db : DictionaryParameters.Decls 1 Nat (Data Nat) where
  core := {
    roles := {
      visible := ⟨[], by simp⟩
      decreasing := by intro i h; cases h
      roles := fun _ => {
        arity := 1
        assoc := fun _ => some none
        defaultsScoped := by simp }
      fields := fun _ => none
      layouts := fun _ => none
      result := fun _ => 0
      methods := fun _ => none
      references := fun _ => none }
    headers := []
    members := []
    references := fun _ => none }
  library := ⟨[], by simp⟩
  decreasing := by intro i h; cases h
  layout _ := .atom
  meaning _ := .base .int
  effects _ _ _ := emptyRow
  body _ := none

private def assignment : DictionaryParameters.Assignment 1 Nat Empty where
  outer := Empty.elim
  nominal _ := .var 0
  visible _ := true
  output _ := .var 0
  row _ := emptyRow

private def showVal : (s : Shape) → PartialEvaluation.Val 1 Nat (Data Nat) s → Option String
  | .atom, .leaf x => some (toString x)
  | .atom, _ => none
  | .pair a b, (x,y) => do return "(" ++ (← showVal a x) ++ ", " ++ (← showVal b y) ++ ")"
  | .arrow .., _ => none

private abbrev T := SourceTerm 1 Nat Nat
private def intTy : ProductPackets.Format Empty := .atom (.base .int)
private def pairTy := ProductPackets.Format.pair intTy intTy
private def reply (depth : Nat) : ProductPackets.Format Empty :=
  Nat.rec pairTy (fun _ t => .pair t intTy) depth

private def send (depth : Nat) : T :=
  Nat.rec (.pair (.var 0) (.lit (.leaf 2)) : T) (fun i t => .pair t (.lit (.leaf (i+3)))) depth

private def call (extend : Bool) (n : Nat) : T :=
  let x : T := if extend then .pair (.var 0) (.var 2) else .var 0
  .handler 1 (.request 1 (send n)) (.var 0) (.app (.var 1) x)

private def expected (n a : Nat) (extend : Bool) : Option String := do
  let sig : Signature Nat Empty := ⟨fun _ => reply n, fun _ => reply (n + extend.toNat)⟩
  let src : Source 1 Nat (Data Nat) :=
    ⟨[], .finish (.bind (.lit (.leaf a)) (.last (call extend n)))⟩
  let some out := ProductPackets.compile sig [0,1] (fun _ => .int) db [] [] src | none
  let .pure (some v) ← execute sig [0,1] db [] out assignment .nil 32 | none
  return "run roots [" ++ (← showVal out.client.layout.shape v) ++ "]\n"

private def source (n a : Nat) (extend : Bool) : String :=
  let ty : String := Nat.rec "(int, int)" (fun _ t => "(" ++ t ++ ", int)") n
  let ret := if extend then "(" ++ ty ++ ", int)" else ty
  let arg : String := Nat.rec "(x, 2)" (fun i t => "(" ++ t ++ ", " ++ toString (i+3) ++ ")") n
  let body := if extend then "(p, x)" else "p"
  s!"act echo:\n    our ask: {ty} -> {ret}\nmy x = {a}\ncatch echo::ask {arg}:\n    echo::ask p, k -> k {body}\n    v -> v\n"

/-- A companion's receiver is slot zero. Free variables live beyond it
and any surrounding recursive functions, independently of how many
adapters the operation signature needs. Check both transport directions
inside a member, and a plain member that never uses an operation. -/
private def captured (keys : List Nat) (recGroup sendPair : Bool) : Option String := do
  let index := 1 + recGroup.toNat
  let body : T := if sendPair then
      .handler 1 (.request 1 (.pair (.var index) (.field (.var 0) 99))) (.var 0)
        (.app (.var 1) (.var 0))
    else .var index
  let members := { db with core := { db.core with
    headers := [⟨0,(99,.atom),[]⟩]
    members := [⟨(0,0),body⟩]
    references := fun _ => some (.companion (0,0)) }}
  let invoke : T := .app (.head 0) (.record 0 (.lit (.leaf 7)))
  let output := if sendPair then FieldInference.Layout.pair .atom .atom else .atom
  let program : RecursiveExecution.Program 1 Nat (Data Nat) :=
    if recGroup then .group (.arrow .atom output) (.lam .atom invoke)
      (.finish (.last (.app (.var 0) (.lit (.leaf 0)))))
    else .finish (.last invoke)
  let sig : Signature Nat Empty := ⟨fun _ => pairTy, fun _ => pairTy⟩
  let some out := ProductPackets.compile sig keys (fun _ => .int) members [.atom]
    [.mono (.pure (.base .int))] ⟨[], program⟩ | none
  let env := OperationalTyping.Env.cons (s := .atom) (F := PartialEvaluation.Result 1 Nat (Data Nat))
    (PartialEvaluation.done (.leaf 23)) .nil
  let .pure (some v) ← execute sig keys members [.atom] out assignment env 2 | none
  showVal out.client.layout.shape v

/-- An unused adapter cannot accidentally satisfy a free variable of a
companion declared without any enclosing lexical bindings. -/
private def unbound (keys : List Nat) : Bool :=
  let members := { db with core := { db.core with
    headers := [⟨0,(99,.atom),[]⟩]
    members := [⟨(0,0),.var 1⟩]
    references := fun _ => some (.companion (0,0)) }}
  let src : Source 1 Nat (Data Nat) :=
    ⟨[], .finish (.last (.app (.head 0) (.record 0 (.lit (.leaf 7)))))⟩
  let sig : Signature Nat Empty := ⟨fun _ => intTy, fun _ => intTy⟩
  (ProductPackets.compile sig keys (fun _ => .int) members [] [] src).isNone

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  unless unbound [] && unbound [1] do
    throw (IO.userError "unbound companion read an adapter")
  for recGroup in [false,true] do
    for keys in [[],[1],[2,1,0]] do
      unless captured keys recGroup false == some "23" do
        throw (IO.userError s!"companion capture changed under {keys}, recursive={recGroup}")
      unless keys.isEmpty || captured keys recGroup true == some "(23, 7)" do
        throw (IO.userError s!"companion request failed under {keys}, recursive={recGroup}")
  IO.println "depth,leaf,extend,root"
  IO.FS.withTempDir fun dir => do
    let file := dir / "echo.yu"
    for depth in [0,1,2,4,8] do
      for leaf in [0,23] do
        for extend in [false,true] do
          let some want := expected depth leaf extend | throw (IO.userError "kernel rejected")
          IO.FS.writeFile file (source depth leaf extend)
          let got ← IO.Process.output {cmd := cli, args := #["run","--print-roots",file.toString]}
          unless got.exitCode == 0 && got.stdout == want && got.stderr.isEmpty do
            throw (IO.userError s!"{depth} {leaf} {extend} expected {want} got {got.stdout} {got.stderr}")
          IO.println s!"{depth},{leaf},{extend},\"{want.trimAscii}\""
